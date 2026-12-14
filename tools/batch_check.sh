#!/usr/bin/env bash
# Batch checker: one runner restores the Lean tree once and checks many pull requests, each in its own sandbox.
# Runs in .github/workflows/batch-check.yml (on main, read-only token, no secrets). Trusted harness: this script, and
# the checker it runs (tools/check.sh, tools/lint.py, tools/prooflen.py), come from main; a pull request contributes
# its one Lean file and nothing else. Verdicts are those of check-proof.yml, step for step (same diff rule, same
# duplicate rule, same lint, same compile and axiom audit); the merger reads them from this job's artifact bv-<shard>
# (tools/batch_verdicts.sh) and gives them exactly as it gives a check-proof run's (tools/verdict_one.sh).
#
#   batch_check.sh worker     long-running (started in the background by the workflow): finds every open pull
#                             request of this shard whose head has no verdict yet (normally via Git alone)
#                             and checks them, newest and oldest interleaved, LANES at a time (a Lean check
#                             uses about one core of the runner's four); see pick() for the order
#   batch_check.sh publish    one round: waits (bounded) for new verdicts and writes $BC/pub (the next step uploads it)
#   batch_check.sh stop       end of the job: no new check, running ones may finish, last publish
#   batch_check.sh once <pr>  check one pull request now and print the verdict (by hand; nothing is recorded)
#
# Each pull request is checked by tools/check.sh inside bubblewrap: no network, empty environment (no token), its own
# pid/ipc/uts/user namespaces, the toolchain, Mathlib and the repository read-only, a fresh writable copy of
# formal-conjectures (its sources and prebuilt libraries) that is thrown away afterwards, a private /tmp, and one output
# directory that only this harness reads. Nothing a check writes survives into another one. A check that fails to
# compile or runs out of time while others ran beside it is checked again alone before that verdict is given, so
# sharing the runner never turns a proof that passes alone into a rejection.
#
# Env: SHARD SHARDS (this job takes the files whose crc32 % SHARDS == SHARD), BC (work dir), WS (checkout of main:
# tools data reductions statements), OMA_FC, ELAN_HOME, BATCH_DEADLINE (unix time: no new check after it), LANES.
# State in $BC: done.tsv (pull request, head, time, optional held proof path, green, fault or failed), rej.tsv (check-proof runs),
# verdicts.jsonl; the census job of the workflow gathers them from the previous run's artifacts.
set -uo pipefail
# OMA_NO_LOCAL_CHECKS=1: the runner's own switch (its .env or service environment): no Lean check here, ever.
if [[ ${OMA_NO_LOCAL_CHECKS:-0} != 0 ]]; then
  echo "OMA_NO_LOCAL_CHECKS=1: tools/batch_check.sh refuses to start: no Lean check on this runner" >&2; exit 9
fi
CMD="${1:-}"
BC="${BC:?}"; WS="${WS:?}"; SHARD="${SHARD:-0}"; SHARDS="${SHARDS:-1}"; LANES="${LANES:-2}"
mkdir -p "$BC/pub"
touch "$BC/done.tsv" "$BC/verdicts.jsonl" "$BC/rej.tsv"
log() { echo "$(date -u +%T) $*"; }
# Seconds between two $EPOCHREALTIME readings with the point taken out (microseconds), as 12.34 (the checks' times lines)
secs() { local c=$(( $2 > $1 ? ($2 - $1 + 5000) / 10000 : 0 )); printf '%d.%02d' $((c / 100)) $((c % 100)); }

# ---- one check, in two parts -----------------------------------------------------------------------------------------
# prepare: everything that reads git (the diff rule, the duplicate rule, the tree the check will see). Runs in the
# worker itself, one at a time, never while main is being refreshed. Returns 0 with $W/verdict.json when that is the
# verdict already, 1 when the sandbox must decide ($W/file names the file).
stage_submission() {
  local W="$1" F="$2"
  mkdir -p "$W/root/$(dirname "$F")" &&
    rm -f "$W/root/$F" &&
    ln "$W/submission.lean" "$W/root/$F"
}

# The batch clone leaves content/ out of its working tree. Read only the
# relevant approved proposal from trusted HEAD for both lint paths.
stage_proposal() {
  local W="$1" id="${2#*/}" path entry
  id="${id%%.*}"
  [[ $id =~ ^[a-z0-9][a-z0-9-]{4,70}$ ]] || return 0
  path="content/proposals/$id.json"
  entry=$(git -C "$WS" ls-tree HEAD -- "$path") || return 1
  [[ $entry == "100644 blob "* || $entry == "100755 blob "* ]] || return 0
  mkdir -p "$W/root/content/proposals" &&
    git -C "$WS" cat-file blob "HEAD:$path" > "$W/root/$path"
}

stage_lint_inputs() {
  local W="$1" F="$2" paths path
  paths=$(python3 -I "$W/root/tools/proof_checkout.py" --prerequisites "$F") || return 1
  mkdir -p "$W/root/reductions" "$W/root/statements" || return 1
  while IFS= read -r path; do
    [[ -n "$path" && $path != content/proposals/* ]] || continue
    [[ -e "$WS/$path" || -L "$WS/$path" ]] || continue
    cp -al -- "$WS/$path" "$W/root/$path" || return 1
  done <<< "$paths"
  stage_submission "$W" "$F"
}

lint_in_sandbox() {
  local W="$1" F="$2" rc=0 t0=${EPOCHREALTIME/[.,]/}
  (ulimit -v 524288 && timeout -k 5 30 bwrap --unshare-all --die-with-parent --new-session --clearenv \
    --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/sbin /sbin --symlink usr/lib /lib --symlink usr/lib64 /lib64 \
    --ro-bind /etc /etc --proc /proc --dev /dev --tmpfs /tmp \
    --ro-bind "$W/root" /work/root --bind "$W/out" /work/out --chdir /work/root \
    --setenv PATH /usr/bin:/bin --setenv HOME /tmp --setenv LANG C.UTF-8 \
    bash tools/check.sh "$F" /work/out/lint.json --batch-lint-only) > "$W/lint.log" 2>&1 || rc=$?
  # its wall time: the check's lint= when the sandbox then only reads this result (sandbox, check_times)
  secs "$t0" "${EPOCHREALTIME/[.,]/}" > "$W/lint.wall"
  case "$rc" in
    0) jq -e --arg file "$F" '.ok == true and .file == $file and (.imports | type == "string")' "$W/out/lint.json" >/dev/null 2>&1 ;;
    1) jq -e --arg file "$F" '.ok == false and .file == $file and .verdict == "rejected" and (.reason | startswith("lint: "))' "$W/out/lint.json" >/dev/null 2>&1 ;;
    *) return 1 ;;
  esac
}

prepare() {  # $1 work dir, $2 PR, $3 merge commit
  local W="$1" PR="$2" M="$3" ST F module
  rm -rf "$W"; mkdir -p "$W/root" "$W/out"
  # A merge commit described from its head (describe_merge_heads) is read through that head: its parent P is an
  # ancestor of M^1, M^1 is on main, M's tree is not M^1's, and P..head is one added file not on main, so the head
  # against its parent shows the same one-file diff and file as the merge commit (tools/batch_heads.py merges).
  M=$(judged_commit "$M")
  # Exactly one new file under proofs/, reductions/ or statements/ (check-proof.yml, same texts).
  git -C "$WS" diff --name-status "$M^1" "$M" > "$W/diff.txt" 2>/dev/null || { echo '{"verdict":"fault","reason":"could not read the pull request diff"}' > "$W/verdict.json"; return 0; }
  if [ "$(wc -l < "$W/diff.txt")" != "1" ]; then
    echo '{"verdict":"rejected","reason":"a pull request must add exactly one file under proofs/, reductions/ or statements/ and change nothing else"}' > "$W/verdict.json"; return 0
  fi
  read -r ST F < "$W/diff.txt"
  if ! printf '%s' "$F" | grep -Eq "^(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean$" || { [ "$ST" != "A" ] && ! { [ "$ST" = "M" ] && printf '%s' "$F" | grep -q '^proofs/'; }; }; then
    echo '{"verdict":"rejected","reason":"the one change must be a new file proofs/<id>.lean, reductions/<id>.R<n>.lean or statements/<id>.lean (letters, digits, _ . - only), or a shorter version of a proofs/<id>.lean already on main"}' > "$W/verdict.json"; return 0
  fi
  git -C "$WS" show "$M:$F" > "$W/submission.lean" 2>/dev/null || { echo '{"verdict":"fault","reason":"could not read the submitted file"}' > "$W/verdict.json"; return 0; }
  # Already on main? (shortest-proof rule for a proof; anything else is turned away)
  # (from the trees, git ls-tree: in the batch job's blob-less clone `cat-file -e` fetches the blob, and a failed fetch
  # read as "not on main" skipped the shortest-proof rule. Present, absent or unknown: main's tree, or the proof on main,
  # that cannot be read is "defer", tried again later and never the author's fault; record() publishes it as a fault)
  local ON
  ON=$(git -C "$WS" ls-tree HEAD -- "$F" 2>/dev/null) ||
    { echo '{"verdict":"defer","reason":"could not read main'"'"'s tree (whether the file is on main): tried again"}' > "$W/verdict.json"; return 0; }
  # (the main this check is prepared against, for remote_check: a new file only; the worker may refresh $WS meanwhile)
  rm -f "$W/main_commit"
  if [[ -z $ON && $ST == A ]]; then git -C "$WS" rev-parse -q --verify HEAD > "$W/main_commit" 2>/dev/null || rm -f "$W/main_commit"; fi
  if [ -n "$ON" ]; then
    if printf '%s' "$F" | grep -q '^proofs/'; then
      git -C "$WS" show "HEAD:$F" > "$W/old.lean" 2>/dev/null ||
        { echo '{"verdict":"defer","reason":"could not read the proof on main (shortest-proof rule): tried again"}' > "$W/verdict.json"; return 0; }
      local RES NEW OLD; read -r RES NEW OLD < <(python3 -I "$WS/tools/prooflen.py" "$W/old.lean" "$W/submission.lean")
      if [ "$RES" != shorter ]; then
        FILE="$F" NEW="$NEW" OLD="$OLD" OUTF="$W/verdict.json" python3 -I -c 'import json,os; json.dump({"verdict":"rejected","reason":"already proved: "+os.environ["FILE"]+" is on main. A new proof replaces it only if it is at least 5% and 20 characters shorter, comments and spaces not counted (yours: "+os.environ["NEW"]+", current: "+os.environ["OLD"]+"); otherwise take another problem"},open(os.environ["OUTF"],"w"))'
        return 0
      fi
    else
      FILE="$F" OUTF="$W/verdict.json" python3 -I -c 'import json,os; json.dump({"verdict":"rejected","reason":"already on main: "+os.environ["FILE"]+" (someone else'"'"'s was merged first); take another problem"},open(os.environ["OUTF"],"w"))'
      return 0
    fi
  fi
  stage_proposal "$W" "$F" ||
    { echo '{"verdict":"defer","reason":"could not read the proposal on main: tried again"}' > "$W/verdict.json"; return 0; }
  printf '%s' "$F" > "$W/file"
  if cp -al "$WS/tools" "$WS/data" "$W/root/"; then
    # prepare runs synchronously. Main cannot refresh between the minimal lint
    # view and an expansion. The sandbox sees only private hard-linked paths.
    if [[ -n ${OMA_FC:-} ]] && grep -Fq -- --batch-lint-only "$W/root/tools/check.sh" 2>/dev/null &&
       stage_lint_inputs "$W" "$F" && lint_in_sandbox "$W" "$F"; then
      if jq -e '.ok == false' "$W/out/lint.json" >/dev/null && mv "$W/out/lint.json" "$W/verdict.json"; then
        return 0
      fi
      if module=$(jq -er 'select(.ok == true).imports' "$W/out/lint.json") &&
         mv "$W/out/lint.json" "$W/lint.json"; then
        if [[ $module == Mathlib || $module == FormalConjectures.* ]]; then return 1; fi
      else
        rm -f "$W/lint.json"
      fi
    fi
    # Merged modules retain the complete fallback tree, from the same main.
    # The same path also handles lint setup failures and older checker scripts.
    if rm -rf "$W/root/reductions" "$W/root/statements" &&
       cp -al "$WS/reductions" "$WS/statements" "$W/root/" &&
       stage_submission "$W" "$F"; then return 1; fi
  fi
  rm -f "$W/file"
  echo '{"verdict":"fault","reason":"could not prepare the trusted checker tree"}' > "$W/verdict.json"; return 0
}

# ---- the checking server (BATCH_REMOTE=1) ---------------------------------------------------------------------------
# With BATCH_REMOTE=1 and LEANFAST_URL, LEANFAST_KEY_ID, LEANFAST_SECRET set, the worker's checks (not `commit`, `early`
# or a check repeated alone) first go to the checking server (tools/leanfast.py, the server the site lanes use in land
# mode), against the main prepare() read the file on ($W/main_commit: a new file, not on that main). ONLY a clear accept
# is kept; anything else (a rejection, no answer, a fault, a timeout, a 429, a main this worker cannot place, no parity
# checks, a proof replacing one on main, a check without the batch lint's result) is checked here as before, so the
# server can only make a check faster and never closes a pull request. An accept is kept when:
#   the result is for this file (id, path, state done) and these exact bytes (content_sha256), not timed out;
#   env_pinned, parity "reviewed", checks compile + guard + axioms (a statement: compile), no "sorry" in log or reason
#   (site_batch_remote.sh r_parity/r_pinned);
#   env_commit is the main sent, or a later main on its first-parent line whose tree differs from it in proofs/ only.
# The verdict is the batch lint's result (problem, kind, polarity: as tools/check.sh writes it) with verdict accepted.
# The merger re-reads the diff and re-runs the lint from main before merging (tools/verdict_one.sh).
remote_check() {  # $1 work dir; 0: $1/verdict.json is the server's accept; 1: check here
  [[ ${CMD:-} == worker && ${BATCH_REMOTE:-0} == 1 && -n ${LEANFAST_URL:-} && -n ${LEANFAST_KEY_ID:-} && -n ${LEANFAST_SECRET:-} ]] || return 1
  local W="$1" F C D out left wait
  [[ $W == /* && -s $W/submission.lean && -s $W/lint.json && -s $W/main_commit && -f $W/root/tools/leanfast.py ]] || return 1
  F=$(<"$W/file") || return 1
  C=$(<"$W/main_commit"); [[ $C =~ ^[0-9a-f]{40}$ ]] || return 1
  jq -e --arg f "$F" '.ok == true and .file == $f' "$W/lint.json" > /dev/null 2>&1 || return 1
  # (never past the run's deadline by much: a check here still has its own time after it)
  wait=${BATCH_REMOTE_WAIT:-420}; [[ $wait =~ ^[0-9]{1,5}$ ]] || wait=420
  if [[ ${BATCH_DEADLINE:-} =~ ^[0-9]+$ ]]; then left=$(( BATCH_DEADLINE - $(date -u +%s) )); (( left < wait )) && wait=$left; fi
  (( wait >= 30 )) || return 1
  D="$W/remote"; rm -rf "$D"; mkdir -p "$D/$(dirname "$F")" && cp "$W/submission.lean" "$D/$F" || return 1
  local T0=${EPOCHREALTIME/[.,]/}
  out=$( (cd "$D" && timeout -k 5 "$wait" python3 -I "$W/root/tools/leanfast.py" batch --commit "$C" "$F") 2> "$W/remote.err" | tail -n 1)
  local T1=${EPOCHREALTIME/[.,]/}
  safe() { LC_ALL=C tr -c '[:print:]' ' ' | LC_ALL=C sed 's/::/:%3A/g; s/##/#%23/g' | head -c 200; }
  [[ -n $out ]] || { log "remote: $F: no answer ($(tail -c 200 "$W/remote.err" 2>/dev/null | safe)): checked here"; return 1; }
  # (the server checks against the newest main it fetched when only proofs changed since the one sent: env_commit then
  # counts when it is on main's first-parent line after the main sent and the two trees differ in proofs/ only, so
  # every statement, reduction, catalogue pin and checker file is the same. Read in a bare clone of its own, one lane
  # at a time: never the worker's checkout)
  local EC EC_OK=0
  EC=$(printf '%s' "$out" | jq -r '.env_commit // "" | strings' 2>/dev/null)
  if [[ $EC =~ ^[0-9a-f]{40}$ && $EC != "$C" ]]; then
    local R="$BC/rmain.git" url chg line fp
    url=$(git -C "$WS" remote get-url origin 2>/dev/null)
    if [[ -n $url ]]; then
      EC_OK=$(
        exec 9> "$BC/rmain.lock"; flock -w 150 9 || { echo 0; exit; }
        [[ -f $R/HEAD ]] || { rm -rf "$R"; git init -q --bare "$R" 2>/dev/null; } || { echo 0; exit; }
        fp=$(git --no-lazy-fetch -C "$R" rev-list --first-parent refs/oma/rmain 2>/dev/null)
        # (main's first-parent history, commits only, at most once a minute)
        if ! LC_ALL=C grep -qxF "$EC" <<< "$fp" &&
           (( $(date -u +%s) - $(cat "$BC/rmain.at" 2>/dev/null || echo 0) >= 60 )); then
          date -u +%s > "$BC/rmain.at"
          GIT_TERMINAL_PROMPT=0 timeout -k 5 90 git -C "$R" fetch -q --no-tags --filter=tree:0 --depth 400 "$url" +refs/heads/main:refs/oma/rmain 2>/dev/null
          fp=$(git --no-lazy-fetch -C "$R" rev-list --first-parent refs/oma/rmain 2>/dev/null)
        fi
        # (EC strictly after C on the first-parent line; then the two root trees, fetched on demand, under a time limit)
        line=$(LC_ALL=C grep -nxE "$EC|$C" <<< "$fp" | cut -d: -f2 | tr '\n' ' ')
        if [[ $line == "$EC $C " ]] &&
           chg=$(GIT_TERMINAL_PROMPT=0 timeout -k 5 60 git -C "$R" diff-tree -r --no-renames --name-only "$C" "$EC" 2>/dev/null) &&
           ! LC_ALL=C grep -qv '^proofs/' <<< "${chg:-proofs/}"; then echo 1; else echo 0; fi
      )
    fi
  fi
  if ! printf '%s' "$out" | EC_OK=$EC_OK C="$C" F="$F" python3 -I -c '
import hashlib, json, os, re, sys
r = json.loads(sys.stdin.read()); C, F = os.environ["C"], os.environ["F"]
assert isinstance(r, dict)
sha = hashlib.sha256(open(sys.argv[1], "rb").read()).hexdigest()
if r.get("verdict") != "accepted" or r.get("id") != F or r.get("path") != F or r.get("state") != "done": sys.exit(1)
if r.get("content_sha256") != sha or r.get("timed_out") is True: sys.exit(1)
if r.get("env_commit") != C and os.environ.get("EC_OK") != "1": sys.exit(1)
checks = r.get("checks") if isinstance(r.get("checks"), list) else []
need = ["compile"] if F.startswith("statements/") else ["compile", "guard", "axioms"]
if r.get("env_pinned") is not True or r.get("parity") != "reviewed" or any(c not in checks for c in need): sys.exit(1)
text = str(r.get("log") or "") + " " + str(r.get("reason") or "")
if not F.startswith("statements/") and re.search("sorry", text, re.I): sys.exit(1)
lint = json.load(open(sys.argv[2]))
assert isinstance(lint, dict) and lint.get("ok") is True and lint.get("file") == F
lint.update(verdict="accepted", reason="", checker="remote")
json.dump(lint, open(sys.argv[3], "w"))
' "$W/submission.lean" "$W/lint.json" "$W/verdict.json.remote" 2>/dev/null; then
    log "remote: $F: $(printf '%s' "$out" | jq -r '"\(.verdict // "?") \(.reason // "" | tostring | .[0:120])"' 2>/dev/null | safe): checked here"
    rm -f "$W/verdict.json.remote"; return 1
  fi
  mv "$W/verdict.json.remote" "$W/verdict.json" || return 1
  printf 'wall=%s remote=1\n' "$(secs "$T0" "$T1")" > "$W/times"
  return 0
}

# Sandbox lint, compilation and axiom audit. The checker copies the read-only
# formal-conjectures template into its private project only after lint passes.
# Mathlib and the toolchain are always read-only.
sandbox() {  # $1 work dir
  local W="$1" F FW RC; rm -f "$W/times" "$W/tail"
  if remote_check "$W"; then return 0; fi
  F=$(cat "$W/file"); FW="$W/up"; mkdir -p "$FW/.lake/packages"
  local TEMPLATE_ARGS=() LINT_ARGS=() CHECK_ARGS=() source name
  if [[ -f "$W/lint.json" ]]; then
    LINT_ARGS=(--ro-bind "$W/lint.json" /work/lint.json)
    CHECK_ARGS=(--batch-lint-result)
  fi
  # A running worker refreshes its checker from main. Keep the old setup
  # available if a refresh installs a checker that predates deferred copying.
  if grep -Fq OMA_FC_TEMPLATE "$W/root/tools/check.sh"; then
    TEMPLATE_ARGS=(--ro-bind "$OMA_FC" /work/fc-template --setenv OMA_FC_TEMPLATE /work/fc-template)
    if grep -Fq OMA_FC_SHARED_SOURCES "$W/root/tools/check.sh"; then
      TEMPLATE_ARGS+=(--setenv OMA_FC_SHARED_SOURCES 1)
      for source in "$OMA_FC"/* "$OMA_FC"/.[!.]* "$OMA_FC"/..?*; do
        [[ -d "$source" && ! -L "$source" ]] || continue
        name="${source##*/}"
        case "$name" in .lake|OMAReductions|OMAStatements) continue ;; esac
        TEMPLATE_ARGS+=(--ro-bind "$source" "$OMA_FC/$name")
      done
    fi
  elif ! { (cd "$OMA_FC" && tar --exclude=./.lake -cf - .) | tar -xf - -C "$FW" &&
           cp -a "$OMA_FC/.lake/build" "$FW/.lake/build"; }; then
    echo '{"verdict":"fault","reason":"could not prepare the formal-conjectures project"}' > "$W/verdict.json"
    rm -rf "$FW"
    return 0
  fi
  # Memory cap per check (a cgroup through systemd-run, where sudo allows it): one heavy proof is killed alone instead
  # of the whole runner (shards died with "The runner has received a shutdown signal", exit 143). Exit 137 = the cap.
  # OOMPolicy=kill: the scope gets memory.oom.group, so when the kernel kills at the cap it kills every process of the
  # scope with SIGKILL, and the check ends with 137 ("out of memory"). With the default (stop), only Lean was killed and
  # systemd then stopped the scope with SIGTERM: timeout relayed it and the check ended 124 (uutils coreutils' timeout,
  # Ubuntu 26.04 runners) or 143 (GNU), with no verdict, as "checker produced no verdict (exit 124)", every time the
  # proof was checked. (systemd may still send its SIGTERM; the kernel's group kill has already ended the check.)
  # CHECK_MEM must be a size systemd takes (6G, 6.5G, 6291456K, bytes, 40%, infinity); any other value runs uncapped,
  # logged once on standard error (systemd-run would refuse every check).
  local CAP=()
  if [ -n "${CHECK_MEM:-}" ] && ! [[ $CHECK_MEM =~ ^([1-9][0-9]{0,14}(\.[0-9]{1,6})?[KMGT]?|[1-9][0-9]{0,2}(\.[0-9]{1,6})?%|infinity)$ ]]; then
    [ -e "$BC/cap.bad" ] || { touch "$BC/cap.bad"; log "memory cap: CHECK_MEM=$CHECK_MEM is not a size systemd takes, checks run uncapped" >&2; }
  elif [ -n "${CHECK_MEM:-}" ] && sudo -n true 2>/dev/null && command -v systemd-run > /dev/null; then
    CAP=(sudo -n systemd-run --quiet --scope -p "MemoryMax=$CHECK_MEM" -p MemorySwapMax=0 -p OOMPolicy=kill --uid="$(id -u)" --gid="$(id -g)" --)
    # probed once per job, at a fixed 1G (whichever cap runs first, 6G or a check alone's, the answer is the same): if
    # the runner cannot make the scope, checks run uncapped as before (never all faults)
    if [ ! -e "$BC/cap.ok" ] && [ ! -e "$BC/cap.no" ]; then
      if sudo -n systemd-run --quiet --scope -p MemoryMax=1G -p MemorySwapMax=0 -p OOMPolicy=kill --uid="$(id -u)" --gid="$(id -g)" -- bwrap --unshare-all --die-with-parent --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib \
          --symlink usr/lib64 /lib64 --proc /proc --dev /dev --tmpfs /tmp /usr/bin/true > /dev/null 2>&1; then touch "$BC/cap.ok"; log "memory cap $CHECK_MEM per check: on"
      else touch "$BC/cap.no"; log "memory cap: systemd-run scope unavailable, checks run uncapped"; fi
    fi
    [ -e "$BC/cap.ok" ] || CAP=()
  fi
  # The optional small lane may run only inside its own enforced scope.
  if [[ ${2:-} == require-cap && ( ${#CAP[@]} == 0 || -e "$BC/cap.no" ) ]]; then return 1; fi
  if (( ${EXTRA_UNTIL:-0} > 0 && ${#CAP[@]} > 0 )); then touch "$W/memory-capped"; fi
  # What the check cost, for the logs ($W/times, check_times): wall time always, measured here; CPU (user + system)
  # and peak memory where GNU time runs (ubuntu-24.04 runners ship /usr/bin/time), from INSIDE the sandbox: GNU time
  # runs check.sh there and writes /work/out/.time when it ends. (From outside it saw none of the check: bubblewrap
  # returns the check's status as soon as its init reports it, without waiting for that init, so the sandbox's CPU and
  # memory never reached GNU time and every line read cpu=0.01 maxrss_mb=8.) The CPU is that of check.sh and every
  # process it waited for (lake, Lean); the peak is that of its largest process (Lean), not the sum the cap counts.
  # GNU time exits with the check's status, 128 + the signal when one ended it, so RC is what it was without it (137
  # under the cap is "out of memory"). The file is in the sandbox's writable /work/out: a submission can misstate these
  # two figures, as it can check.sh's phases (below); they are only logged, and wall is not theirs to change.
  # (The sandbox sees /usr only. Tests, whose stub bubblewrap runs on the host, give a stub GNU time.)
  local TIMED=() GNU_TIME=/usr/bin/time T0
  [[ ${OMA_TEST_STUB_BWRAP:-} == 1 && -n ${OMA_GNU_TIME:-} ]] && GNU_TIME=$OMA_GNU_TIME
  rm -f "$W/out/.time"
  if "$GNU_TIME" -o /dev/null -f %e true 2>/dev/null; then
    TIMED=("$GNU_TIME" -o /work/out/.time -f '%U %S %M')
  fi
  T0=${EPOCHREALTIME/[.,]/}
  "${CAP[@]}" timeout -k 30 3400 bwrap --unshare-all --die-with-parent --new-session --clearenv \
    --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/sbin /sbin --symlink usr/lib /lib --symlink usr/lib64 /lib64 \
    --ro-bind /etc /etc --proc /proc --dev /dev --tmpfs /tmp \
    --ro-bind "$ELAN_HOME" "$ELAN_HOME" \
    --bind "$FW" "$OMA_FC" --ro-bind "$OMA_FC/.lake/packages" "$OMA_FC/.lake/packages" \
    "${TEMPLATE_ARGS[@]}" "${LINT_ARGS[@]}" \
    --ro-bind "$W/root" /work/root --bind "$W/out" /work/out --chdir /work/root \
    --setenv PATH "$ELAN_HOME/bin:/usr/bin:/bin" --setenv HOME /tmp --setenv LANG C.UTF-8 \
    --setenv ELAN_HOME "$ELAN_HOME" --setenv OMA_FC "$OMA_FC" \
    "${TIMED[@]}" bash tools/check.sh "$F" /work/out/verdict.json "${CHECK_ARGS[@]}" > "$W/sandbox.log" 2>&1
  RC=$?
  local T1=${EPOCHREALTIME/[.,]/} c kv U S M TIMES PH=() num='^[0-9]{1,9}\.[0-9]{2}$' name names='prepare|stage|build|lean|audit|total'
  local -A got=()
  TIMES="wall=$(secs "$T0" "$T1")"
  # (GNU time's last line; a line before it says how the check ended. The sandbox could put anything at that path
  # (a FIFO, a link to /dev/zero or to a host file, a directory): a regular file only, read with bounds and a timeout,
  # and its figures as decimal, whatever zeros lead.)
  if [[ -f $W/out/.time && ! -L $W/out/.time ]] &&
      read -r U S M < <(timeout -k 1 5 tail -c 4096 -- "$W/out/.time" 2>/dev/null | tail -n 1 | head -c 64) &&
      [[ $U =~ $num && $S =~ $num && $M =~ ^[0-9]{1,12}$ ]]; then
    c=$(( 10#${U/./} + 10#${S/./} )); printf -v kv ' cpu=%d.%02d maxrss_mb=%d' $((c / 100)) $((c % 100)) $(( (10#$M + 512) / 1024 ))
    TIMES+=$kv
  fi
  # With --batch-lint-result the lint ran before, in its own sandbox: its time is lint_in_sandbox's (lint=), and
  # tools/check.sh's first phase only reads that result (lintread=).
  if (( ${#CHECK_ARGS[@]} )); then
    names="lintread|$names"
    if [[ -s $W/lint.wall && $(<"$W/lint.wall") =~ ^[0-9]{1,7}\.[0-9]{2}$ ]]; then TIMES+=" lint=${BASH_REMATCH[0]}"; fi
  else
    names="lint|$names"
  fi
  # Then tools/check.sh's phases, from the last `check times:` line it printed. The log is written inside the sandbox,
  # where the submission's code can print lines of its own, of any number and length, or kill check.sh before its line:
  # only the log's last 64 KiB are read and 256 bytes of the last such line there; of it, only the phase names above
  # with up to 7-digit seconds, the first of each, in check.sh's order. Never wall or the lint above (measured out
  # here) nor cpu and maxrss_mb (GNU time's file, above): a forged line can at most misstate check.sh's own phases.
  read -ra PH < <(tail -c 65536 "$W/sandbox.log" 2>/dev/null | LC_ALL=C grep -a '^check times: ' | tail -n 1 | head -c 256 | LC_ALL=C tr -d '\000')
  for kv in "${PH[@]:2}"; do
    [[ $kv =~ ^($names)=([0-9]{1,7}\.[0-9]{2})$ ]] || continue
    [[ -n ${got[${BASH_REMATCH[1]}]:-} ]] || got[${BASH_REMATCH[1]}]=${BASH_REMATCH[2]}
  done
  for name in ${names//|/ }; do [[ -z ${got[$name]:-} ]] || TIMES+=" $name=${got[$name]}"; done
  printf '%s\n' "$TIMES" > "$W/times"
  if [ -s "$W/out/verdict.json" ]; then cp "$W/out/verdict.json" "$W/verdict.json"
  else
    # No verdict: the end of the sandbox's log (what lake, Lean or the shell said last, before check.sh's times line),
    # for the runner's log only (check_tail): one line, its last 6 lines joined by " | ", printable ASCII, 600 bytes.
    # It is the submission's output as much as the checker's, as the compiler log in a verdict is: tools/batch_pr.sh and
    # the worker log it (public pull requests); tools/site_batch.sh does not (a site receipt is not public until it lands).
    # In a runner's log a line can carry workflow commands (`::name::`, legacy `##[name]`): no "::" or "##" is left
    # (":%3A", "#%23"), so the submission's text stays text there.
    { tail -c 8192 "$W/sandbox.log" | LC_ALL=C tr -d '\000' | LC_ALL=C grep -av '^check times: ' | tail -n 6 |
        LC_ALL=C sed 's/::/:%3A/g; s/##/#%23/g; s/$/ | /' | LC_ALL=C tr -d '\n' | LC_ALL=C tr -c '[:print:]' ' ' |
        tail -c 600; } > "$W/tail" 2>/dev/null || true
    if [ "$RC" = 137 ] && [ "${#CAP[@]}" -gt 0 ]; then printf '{"verdict":"fault","reason":"checker produced no verdict: out of memory (over %s)"}' "$CHECK_MEM" > "$W/verdict.json"
    else printf '{"verdict":"fault","reason":"checker produced no verdict (exit %s)"}' "$RC" > "$W/verdict.json"; fi
  fi
  rm -rf "$FW"
}

# The check's line for the logs, when it reached the sandbox: `check times: wall=812.40 cpu=790.12 maxrss_mb=3412
# lint=0.21 lintread=0.00 prepare=1.30 build=5.80 lean=801.02 audit=0.90 total=809.23` (wall: the whole sandboxed
# check; lint: the earlier lint sandbox, outside wall and total; lintread to total: tools/check.sh's own phases, inside
# it, and lint instead of lintread when the lint ran there). On standard error or in the worker's log, never on standard
# output: `commit` prints one verdict line there (tools/site_batch.sh and tools/batch_pr.sh read its last line).
check_times() { [[ -s $1/times ]] && echo "check times: $(<"$1/times")"; }
# A check that ended with no verdict: the end of its sandbox's log, `check tail: <its last lines, joined by " | ">`
check_tail() { [[ -s $1/tail ]] && echo "check tail: $(<"$1/tail")"; }

# ---- record a verdict ------------------------------------------------------------------------------------------------
# Only the fields the merger reads, with their types checked; the pull request and commits come from here, never from
# the file a check wrote. A fault is retried (up to 3 checks) before it is published.
record() {  # $1 work dir, $2 PR, $3 merge, $4 head; sets RECORDED=1 once the verdict is kept for publishing
  local W="$1" PR="$2" M="$3" H="$4" OUT V; RECORDED=0
  OUT=$(BC="$BC" PR="$PR" M="$M" H="$H" python3 -I - "$W/verdict.json" <<'PY'
import json, os, sys, time
try:
    d = json.load(open(sys.argv[1]))
    assert isinstance(d, dict)
except Exception:
    d = {"verdict": "fault", "reason": "unreadable verdict"}
v = d.get("verdict")
if v == "defer":   # (prepare: main could not be read; the merger's pipeline knows faults, which it retries)
    v = "fault"
if v not in ("accepted", "rejected", "fault"):
    v, d["reason"] = "fault", "unknown verdict"
s = lambda k: d.get(k) if isinstance(d.get(k), str) else None
retry = os.path.join(os.environ["BC"], "recheck.tsv")
rechecked = False
if os.path.isfile(retry):
    with open(retry) as rows:
        rechecked = any(row.split()[:2] == [os.environ["PR"], os.environ["H"]] for row in rows)
print(json.dumps({"pr": int(os.environ["PR"]), "head": os.environ["H"], "merge": os.environ["M"], "verdict": v,
                  "reason": (s("reason") or "")[:2000], "problem": s("problem"), "kind": s("kind"),
                  "polarity": s("polarity"), **({"rechecked": True} if rechecked else {}), "t": int(time.time())}, ensure_ascii=False))
PY
)
  [ -n "$OUT" ] || return 0
  V=$(printf '%s' "$OUT" | python3 -I -c 'import json,sys;print(json.load(sys.stdin)["verdict"])')
  # A worker may have copied main just before a prerequisite landed. Its presence
  # in the merge's first parent is a reason to refresh main. Only a complete
  # new check can decide the submission. A prerequisite missing from the merge's first parent too is a proof filed
  # before its statement or reduction (owner's rule, 30 Nov, #146024): that rejection is published, even when main
  # has the prerequisite by now, and the merger closes the pull request for good (verdict_one.sh, filed-early).
  if [[ $V == rejected && -s "$W/file" ]] && grep -q '"missingPrerequisite"' "$W/verdict.json"; then
    local dependency entry proof problem first="$M^1"
    # No merge ref (the head stands in for it, read_open_refs): the merge GitHub would make has main now as first parent.
    if [[ $M == "$H" ]]; then first=HEAD; fi
    dependency=$(jq -er '.missingPrerequisite | strings' "$W/verdict.json") || dependency=""
    proof=$(<"$W/file")
    problem=${proof#proofs/}
    local pattern="^proofs/[A-Za-z0-9_.'-]+\.lean$"
    if [[ $proof =~ $pattern ]] &&
       { [[ $dependency == "statements/$problem" ]] ||
         [[ $problem =~ ^(.+\.R[0-9]{1,2})\.H[1-4]\.lean$ && $dependency == "reductions/${BASH_REMATCH[1]}.lean" ]]; } &&
       [[ ! -e "$W/root/$dependency" ]]; then
      # Described from its head (describe_merge_heads): the rule reads main as GitHub merged it (the merge commit's
      # first parent), so this one merge commit is fetched now, the only time that route needs it (by SHA, else by its
      # ref as fetch_batch_refs does; a ref that moved since leaves M missing: a fault, retried).
      if [[ $first != HEAD && $(judged_commit "$M") != "$M" ]] &&
         ! { { git -C "$WS" fetch -q --no-tags --depth 2 origin "+$M:refs/oma/m/$PR" 2>/dev/null ||
               git -C "$WS" fetch -q --no-tags --depth 2 origin "+refs/pull/$PR/merge:refs/oma/m/$PR" 2>/dev/null; } &&
             [[ $(git --no-lazy-fetch -C "$WS" rev-parse -q --verify "$M^2" 2>/dev/null) == "$H" ]]; }; then
        V=fault
      elif [[ ! -f "$WS/$dependency" ]]; then
        if [[ $first == HEAD ]]; then
          refresh_worker_main || V=fault
        elif entry=$(git -C "$WS" ls-tree "$M^1" -- "$dependency" 2>/dev/null); then
          case "$entry" in
            "100644 blob "*|"100755 blob "*) refresh_worker_main || V=fault ;;
          esac
        else
          V=fault
        fi
      fi
      if [[ $V == fault ]]; then
        OUT=$(jq -c '.verdict = "fault" | .reason = "could not verify the prerequisite against main"' <<< "$OUT") || return 0
      elif [[ -f "$WS/$dependency" ]] && [[ $(git -C "$WS" ls-tree "$first" -- "$dependency" 2>/dev/null) == 100[67][45][45]" blob "* ]]; then
        log "#$PR: main now has the prerequisite; keeping this head eligible for a full check"
        return 0
      fi
    fi
  fi
  if [ "$V" = fault ]; then
    local T; T=$(( $(cat "$BC/tries.$PR.$H" 2>/dev/null || echo 0) + 1 )); echo "$T" > "$BC/tries.$PR.$H"
    if [ "$T" -lt 3 ]; then log "#$PR ${H:0:10}: fault (attempt $T), retried later: $(printf '%s' "$OUT" | head -c 300)"; return 0; fi
  fi
  local finished; finished=$(date -u +%s)
  printf '%s\n' "$OUT" >> "$BC/verdicts.jsonl"
  # One row survives publication, a restart and shard reassignment. The path
  # comes from the checked diff, never the PR title or the verdict's problem.
  # A fault is never a rejection. Keep the prior verified path if this
  # attempt could not read the file. Only verdicts.jsonl conveys a verdict.
  local mark=""
  if [[ -s "$W/file" && $(<"$W/file") == proofs/* ]]; then
    if [[ $V == rejected ]]; then mark=failed; else mark=$(<"$W/file"); fi
  elif [[ $V == fault && ! -s "$W/file" ]]; then
    mark=$(awk -F '\t' -v p="$PR" -v h="$H" '$1 == p && ("h" $2) == ("h" h) && $4 ~ /^proofs\// {path=$4}
      END {print path}' "$BC/done.tsv")
    mark=${mark:-fault}
  fi
  printf '%s\t%s\t%s%s\n' "$PR" "$H" "$finished" "${mark:+$'\t'$mark}" >> "$BC/done.tsv"; RECORDED=1
  log "#$PR ${H:0:10}: $V $(printf '%s' "$OUT" | python3 -I -c 'import json,sys;print(json.load(sys.stdin)["reason"][:120])')"
}

# Retry explicit resource failures alone, or ambiguous failures when another
# check could have competed for the runner.
needs_solo_retry() {  # $1 work dir, $2 whether another check overlapped
  python3 -I -c 'import json,sys
try: d = json.load(open(sys.argv[1]))
except Exception: sys.exit(1)
r = d.get("reason") or ""
resource = r.startswith(("timeout:", "checker produced no verdict: out of memory", "checker infrastructure:")) or (r.startswith("does not compile (exit ") and r.endswith(": killed)"))
ambiguous = r.startswith(("does not compile", "compiler reported errors", "checker produced no verdict", "could not build"))
sys.exit(0 if d.get("verdict") in ("rejected", "fault") and (resource or (sys.argv[2] == "1" and ambiguous)) else 1)' "$1/verdict.json" "$2"
}

# CHECK_MEM_ALONE (default 13G): the memory cap of a check the runner runs alone (a second try, alone), where
# CHECK_MEM (6G) is the cap of checks that share it. check-proof.yml checks one file on the same 16 GB runner uncapped,
# so a proof that needs 6-13 GB is accepted there and must not fail here every time it is checked again alone.
# A value that is not a size systemd takes (as CHECK_MEM, tools/batch_check.sh sandbox()) is taken as 13G; without a
# valid CHECK_MEM (no cap) none is set.
# (Also in tools/batch_lib.sh, for tools/batch_pr.sh and tools/site_batch.sh: this file stands alone.)
alone_mem() { local m=${CHECK_MEM_ALONE:-13G}
  [[ ${CHECK_MEM:-} =~ ^([1-9][0-9]{0,14}(\.[0-9]{1,6})?[KMGT]?|[1-9][0-9]{0,2}(\.[0-9]{1,6})?%|infinity)$ ]] || { echo ""; return; }
  [[ $m =~ ^([1-9][0-9]{0,14}(\.[0-9]{1,6})?[KMGT]?|[1-9][0-9]{0,2}(\.[0-9]{1,6})?%|infinity)$ ]] || m=13G; echo "$m"; }

# ---- what to check next ----------------------------------------------------------------------------------------------
# Every open pull request whose current head has no verdict yet: none from this checker (done.tsv, all shards) and no
# rejection by check-proof.yml (rej.tsv, from the census job). Pull requests are grouped by the one file they add or
# change; a group belongs to shard crc32(file) % SHARDS, and inside a group the oldest pull request is checked first and
# alone. This orders known, open PRs by number within this picker. It cannot order a PR whose path is still unknown
# or prevent an independent merge. One pick in three takes the group with the freshest head (new submissions are answered in
# minutes), one the freshest group among heads older than the census (those check-proof never answered), the third
# the group with the oldest pull request (the backlog drains in filing order).
# An earlier pull request this checker answered whose verdict the merger has not given yet (done.tsv, no
# pr.<n>.<head> receipt in reviewed.tsv) keeps its file's turn: its later copies wait. A verdict lost on the way
# (30 Nov - 1 Dec: about 3,950 open heads) otherwise dropped the first filing out of its group, and later copies of
# the same proof were checked and merged first. The census lists such a head in recheck.tsv after 6 hours, and it is
# then checked again in its place. Even without a receipt snapshot, keep accepted proofs ahead of later submissions
# until reviewed, requeued or no longer open at that head.

# All 64 shards: until 30 Nov shards 32-63 still fetched every open pull request's merge ref by name (about 35,000,
# 100 per fetch) before their first pick. That took 66-85 minutes of their 90 (shard 35 at 12:22: 79 minutes, one PR
# checked) and from 16:10 more than 90, so half the fleet timed out with no verdict at all. Their own routes are in
# their artifacts like everyone else's (batch_routes.py publish runs on every shard).
uses_pinned_refs() {
  (( (SHARDS >= 8 && SHARD < 8) || SHARDS == 64 ))
}

# No new fetch after the worker's deadline (or a stop): describe() could otherwise keep a shard fetching refs past its
# job's limit, so it published nothing and its Stop step could not finish either. What was fetched is still described.
past_deadline() {
  (( ${BATCH_DEADLINE:-0} > 0 && $(date -u +%s) >= BATCH_DEADLINE )) || [[ -e "$BC/stop" ]]
}

# Pull requests with no merge ref. Since 30 Nov ~18:20 UTC GitHub has not computed the test merge of most new
# pull requests: no refs/pull/<n>/merge, so check-proof cannot start (startup_failure) and read_open_refs never listed
# them. While .github/batch-head-routes is on main, the census describes such a pull request once from its head
# (tools/batch_heads.py: one parent that main contains, exactly one added file, not on main: the diff GitHub's merge
# would show) and its owner checks it with the head in place of the merge commit. Every pull request that has a merge
# ref keeps its route exactly as before; delete the file to go back.
head_routes_on() { [[ -n $(git --no-lazy-fetch -C "$WS" ls-tree --name-only HEAD -- .github/batch-head-routes 2>/dev/null) ]]; }

# main's commits only (no trees), HEAD_GRAPH_DEPTH deep: tools/batch_heads.py finds a head's parent among them.
head_graph() {  # $1 a main commit the graph must hold
  local graph="$BC/graph.git"
  if [[ ! -d $graph ]]; then
    git init -q --bare "$graph" && git -C "$graph" remote add origin "$(git -C "$WS" remote get-url origin)" &&
      git -C "$graph" config remote.origin.promisor true && git -C "$graph" config remote.origin.partialclonefilter tree:0 || return 1
  fi
  git --no-lazy-fetch -C "$graph" cat-file -e "$1^{commit}" 2>/dev/null ||
    { local t; t=$(cut_secs "$(fetch_deadline)" 120); (( t > 0 )) && timeout -k 5 "$t" git -C "$graph" fetch -q --no-tags --filter=tree:0 --depth "${HEAD_GRAPH_DEPTH:-20000}" origin "$1"; }
}

# time_left <deadline>: seconds left before it (0 when past), or 999999 with no deadline (0)
time_left() { if (( ${1:-0} > 0 )); then local l=$(( $1 - $(date -u +%s) )); echo $(( l > 0 ? l : 0 )); else echo 999999; fi; }
# cut_secs <deadline> <cap>: the cap, or the time left before the deadline when less
cut_secs() { local l; l=$(time_left "$1"); echo $(( l < $2 ? l : $2 )); }
# fetch_named <deadline> <fetch options...>: refspecs on stdin fetched 100 at a time (the named-ref fallback), each
# fetch cut at 120 s or the time left, none started past the deadline (0: none)
fetch_named() {
  local dl=$1 t; shift; local -a specs=() part=()
  mapfile -t specs
  local i
  for (( i=0; i<${#specs[@]}; i+=100 )); do
    [[ ! -e $BC/stop ]] || return 0
    t=$(cut_secs "$dl" 120); (( t > 0 )) || return 0
    part=("${specs[@]:i:100}")
    timeout -k 5 "$t" git -C "$WS" fetch -q --no-tags "$@" origin "${part[@]}" 2>/dev/null || true
  done
}

# fetch_deadline: the earlier of HEAD_DEADLINE and BATCH_DEADLINE that is set (0: neither)
fetch_deadline() {
  local h=${HEAD_DEADLINE:-0} b=${BATCH_DEADLINE:-0}
  if (( h > 0 && b > 0 )); then echo $(( h < b ? h : b )); elif (( h > 0 )); then echo "$h"; else echo "$b"; fi
}
# Heads by SHA from one trusted listing, 400 at a time, as fetch_batch_refs does for merge commits ($2: extra options).
fetch_heads() {  # $1 rows "pr head"
  local offset; local -a refs=() chunk=() named=()
  mapfile -t refs < <(awk '{print "+" $2 ":refs/oma/h/" $1}' "$1")
  for (( offset=0; offset<${#refs[@]}; offset+=400 )); do
    if past_deadline || (( ${HEAD_DEADLINE:-0} > 0 && $(date -u +%s) >= HEAD_DEADLINE )); then
      log "heads: deadline reached, $(( ${#refs[@]} - offset )) heads left unfetched"; return 0
    fi
    chunk=("${refs[@]:offset:400}")
    # depth 2: the head and its parent, nothing older, whatever history a head brings (each fetch cut at 300 s, 120 s
    # in the census's discovery, or at what is left before the earlier of HEAD_DEADLINE and BATCH_DEADLINE; one cut
    # there ends the heads' fetching, the fallback too)
    local hdl t cap=300
    hdl=$(fetch_deadline); [[ ${CMD:-} == discover ]] && cap=120
    t=$(cut_secs "$hdl" "$cap"); (( t > 0 )) || return 0
    timeout -k 5 "$t" git -C "$WS" fetch -q --no-tags --depth 2 "${@:2}" origin "${chunk[@]}" 2>/dev/null && continue
    if (( hdl > 0 )) && (( $(time_left "$hdl") == 0 )); then log "heads: deadline reached during a fetch"; return 0; fi
    named=(); for spec in "${chunk[@]}"; do named+=("+refs/pull/${spec##*/}/head:${spec#*:}"); done
    printf '%s\n' "${named[@]}" | fetch_named "$hdl" --depth 2 "${@:2}"
  done
}

# Merge commits with their two parents (main as GitHub merged it, the head) as commit objects only, 400 by SHA from the
# same trusted listing, into a store of their own (no trees: three small objects each, nothing for GitHub to
# delta-compress): enough for tools/batch_heads.py merges to keep only the merges that provably read the same through
# their head (GitHub's merge of this very head, on main, the head's parent an ancestor of main as merged, a tree that
# differs from main as merged).
probe_merges() {  # $1 rows "pr head merge", $2 main (in $BC/graph.git); prints the rows provably read the same via the head
  local store="$BC/merges.git" offset rc; local -a refs=()
  if [[ ! -d $store ]]; then
    git init -q --bare "$store" && git -C "$store" remote add origin "$(git -C "$WS" remote get-url origin)" &&
      git -C "$store" config remote.origin.promisor true && git -C "$store" config remote.origin.partialclonefilter tree:0 || return 1
  fi
  mapfile -t refs < <(awk '{print "+" $3 ":refs/oma/m/" $1}' "$1")
  for (( offset=0; offset<${#refs[@]}; offset+=400 )); do
    if past_deadline; then log "heads: deadline reached, $(( ${#refs[@]} - offset )) merge commits not probed" >&2; break; fi
    # a chunk that fails (a commit no longer advertised) is simply not judged from its heads: today's path takes it.
    # One that times out ends the probe: a slow GitHub is not asked twice for the same rows (probe, then merge fetch).
    local t; t=$(cut_secs "${BATCH_DEADLINE:-0}" 120); (( t > 0 )) || break
    rc=0; timeout -k 5 "$t" git -C "$store" fetch -q --no-tags --depth 2 --filter=tree:0 origin "${refs[@]:offset:400}" 2>/dev/null || rc=$?
    if (( rc == 124 || rc == 137 )); then log "heads: merge probe timed out, $(( ${#refs[@]} - offset )) merge commits fetched as before" >&2; break; fi
  done
  local -a skip=()
  if [[ $CMD == worker ]]; then skip=("$BC/merge_ineligible.txt"); fi
  python3 -I "$WS/tools/batch_heads.py" merges "$store" "$BC/graph.git" "$2" "${skip[@]}" < "$1"
}

# Pull requests that have a merge ref, while .github/batch-head-routes is on main. A merge commit M that probe_merges
# keeps (M = GitHub's merge of the current head; M^1 on main; the head's one parent P an ancestor of M^1; M's tree not
# M^1's) and whose head tools/batch_heads.py describe proves (P..head exactly one added file
# proofs|reductions|statements/<id>.lean; not on main) has M^1..M equal to P..head and M:<file> equal to head:<file>
# (batch_heads.py merges says why). It gets the very meta.tsv row its merge commit gives (merge, head, head time, 1,
# file, 1: same routes, same picks, same published route files), and via-head.tsv names the head that prepare() reads
# in place of the merge commit. The merge commit's trees (a ~2 MB proofs/ tree per pull request) and main as GitHub
# merged it are not fetched. A worker also avoids downloading trees for a proven stale or empty merge.
# Everything else (including missing objects) keeps the full path in new_rest.txt.
describe_merge_heads() {
  local main; local -a filter=()
  cp "$BC/new.txt" "$BC/new_rest.txt" || return 1
  if [[ $CMD == discover ]]; then filter=(--filter=blob:none); fi
  git -C "$WS" for-each-ref --format='%(refname:lstrip=3) %(objectname)' refs/oma/m/ > "$BC/fetched.txt"
  # merge commits already held cost nothing more: they keep today's path
  awk 'FILENAME == ARGV[1] {f[$1] = $2; next} $2 != $3 && f[$1] != $3' "$BC/fetched.txt" "$BC/new.txt" > "$BC/merge_rows.txt"
  [[ -s $BC/merge_rows.txt ]] || return 0
  main=$(git -C "$WS" rev-parse -q --verify refs/oma/main || git -C "$WS" rev-parse HEAD) && head_graph "$main" ||
    { log "heads: main's commit graph unavailable, merge commits fetched as before" >&2; return 0; }
  : > "$BC/merge_ineligible.txt" || return 0
  probe_merges "$BC/merge_rows.txt" "$main" > "$BC/merge_fresh.txt" || return 0
  if [[ -s $BC/merge_ineligible.txt ]]; then
    # Omit only the exact (PR, head, merge) in this pass. A changed ref is
    # eligible immediately. No negative verdict or persistent route is written.
    awk 'FILENAME == ARGV[1] {s[$1,$2,$3]=1; next} !(($1,$2,$3) in s)' \
      "$BC/merge_ineligible.txt" "$BC/new.txt" > "$BC/merge_pending.txt" || return 1
    cp "$BC/merge_pending.txt" "$BC/new_rest.txt" || return 1
    log "heads: skipped trees for $(wc -l < "$BC/merge_ineligible.txt") stale or empty merges" >&2
  fi
  [[ -s $BC/merge_fresh.txt ]] || return 0
  awk '{print $1, $2}' "$BC/merge_fresh.txt" > "$BC/merge_heads.txt"
  fetch_heads "$BC/merge_heads.txt" "${filter[@]}"
  python3 -I "$WS/tools/batch_heads.py" describe "$WS" "$BC/graph.git" "$main" < "$BC/merge_heads.txt" > "$BC/merge_described.txt" || return 0
  awk -F'\t' 'FILENAME == ARGV[1] {split($0, f, " "); m[f[1] " " f[2]] = f[3]; next}
       $3 != "-" && (($1 " " $2) in m) {print m[$1 " " $2] "\t" $2 "\t" $3}' \
    "$BC/merge_fresh.txt" "$BC/merge_described.txt" > "$BC/merge_proved.tsv"
  : > "$BC/merge_proved.txt"
  cut -f2 "$BC/merge_proved.tsv" | git --no-lazy-fetch -C "$WS" log --no-walk=unsorted --stdin --format='%H %ct' > "$BC/merge_times.txt" 2>/dev/null
  awk -F'\t' -v meta="$BC/meta.tsv" -v via="$BC/via-head.tsv" -v proved="$BC/merge_proved.txt" \
      'FILENAME == ARGV[1] {split($0, f, " "); t[f[1]] = f[2]; next}
       ($2 in t) {print $1 "\t" $2 "\t" t[$2] "\t1\t" $3 "\t1" >> meta; print $1 "\t" $2 >> via; print $1 >> proved}' \
    "$BC/merge_times.txt" "$BC/merge_proved.tsv"
  # new.txt itself stays whole: discover() publishes its exact routes from it and meta.tsv
  awk 'FILENAME == ARGV[1] {p[$1] = 1; next} !($3 in p)' "$BC/merge_proved.txt" "$BC/new_rest.txt" > "$BC/merge_remaining.txt" &&
    mv "$BC/merge_remaining.txt" "$BC/new_rest.txt" || return 1
  log "heads: $(wc -l < "$BC/merge_proved.txt") of $(wc -l < "$BC/merge_rows.txt") merge refs described from their heads (merge trees not fetched)" >&2
}

# The commit prepare() reads for a listed merge commit: the head that describe_merge_heads described it from
# (via-head.tsv), otherwise the merge commit itself.
judged_commit() {  # $1 merge commit
  [[ -s $BC/via-head.tsv ]] && awk -v m="$1" '$1 == m {h = $2} END {if (h == "") exit 1; print h}' "$BC/via-head.tsv" || echo "$1"
}

# The workflow may already have loaded these routes. Read the same trusted
# census once for any additional shards enabled in this worker version.
load_worker_routes() {
  local census="${BATCH_CENSUS:-/mnt/oma/census}" routes
  routes="$census/routes.tsv"
  if uses_pinned_refs && [[ ! -e "$BC/other_routes.tsv" && -s "$routes" ]]; then
    python3 -I "$WS/tools/batch_routes.py" load "$routes" "$BC/other_routes.tsv" "$SHARD" "$SHARDS" || rm -f "$BC/other_routes.tsv"
  fi
  if uses_pinned_refs && [[ -s "$census/discovery.tsv" ]]; then
    python3 -I "$WS/tools/batch_routes.py" load-exact "$census/discovery.tsv" "$BC/other_exact.tsv" "$SHARD" "$SHARDS" ||
      rm -f "$BC/other_exact.tsv"
  fi
  if [[ -s "$census/head-routes.tsv" ]] && head_routes_on; then
    python3 -I "$WS/tools/batch_routes.py" load-heads "$census/head-routes.tsv" "$BC/head_routes.tsv" "$SHARD" "$SHARDS" ||
      rm -f "$BC/head_routes.tsv"
  fi
}

# Fetch the immutable merge commits from one trusted ls-remote listing. If a
# commit is no longer advertised, use the ordinary named-ref reads for that
# chunk. describe() always checks what arrived against the original listing.
fetch_batch_refs() {
  local offset spec
  local -a refs=() chunk=() named=() filter=()
  # The census derives routes from trees, with rename detection disabled.
  # Leave fetching the submitted blobs to the worker that checks them.
  # (the census's discovery: each fetch cut at 120 s or at what is left before BATCH_DEADLINE; a fetch cut there ends
  # the fetching, the named-ref fallback too, so the chunk is described and published before the census's wait ends)
  local bounded=0 cap=120 t
  if [[ $CMD == discover ]]; then filter=(--filter=blob:none); bounded=1
  elif [[ $CMD == worker ]] && (( ${BATCH_DEADLINE:-0} > 0 )); then bounded=1; cap=300; fi
  mapfile -t refs < <(awk '$1 ~ /^[0-9]+$/ && length($3) == 40 && $3 ~ /^[0-9a-f]+$/ {
    print "+" $3 ":refs/oma/m/" $1
  }' "$BC/missing.txt")
  for (( offset=0; offset<${#refs[@]}; offset+=400 )); do
    if past_deadline; then log "batch: deadline reached, $(( ${#refs[@]} - offset )) merge refs left unfetched"; return 0; fi
    chunk=("${refs[@]:offset:400}")
    if (( bounded )); then
      t=$(cut_secs "${BATCH_DEADLINE:-0}" "$cap"); (( t > 0 )) || return 0
      timeout -k 5 "$t" git -C "$WS" fetch -q --no-tags --depth 2 "${filter[@]}" origin "${chunk[@]}" 2>/dev/null && continue
      if past_deadline; then log "batch: deadline reached during a fetch"; return 0; fi
    elif git -C "$WS" fetch -q --no-tags --depth 2 "${filter[@]}" origin "${chunk[@]}" 2>/dev/null; then continue; fi
    named=()
    for spec in "${chunk[@]}"; do
      named+=("+refs/pull/${spec##*/}/merge:${spec#*:}")
    done
    if (( bounded )); then printf '%s\n' "${named[@]}" | fetch_named "${BATCH_DEADLINE:-0}" --depth 2 "${filter[@]}"
    else printf '%s\n' "${named[@]}" | xargs -r -n 100 git -C "$WS" fetch -q --no-tags --depth 2 "${filter[@]}" origin 2>/dev/null || true; fi
  done
}

# A failed diff-tree can emit part of a merge's file list. Retry in at most
# eight local groups so one unreadable tree need not hold all the others.
retry_batch_diffs() {
  local count size
  local -a parents=()
  : > "$BC/new_diffs.txt" || return 1
  count=$(wc -l < "$BC/new_parents.txt") || return 1
  size=$(( (count + 7) / 8 ))
  (( size > 0 )) || return 0
  while mapfile -t -n "$size" parents && (( ${#parents[@]} )); do
    if printf '%s\n' "${parents[@]}" | awk 'NF == 3 {print $1, $2}' |
        git --no-lazy-fetch -C "$WS" diff-tree --stdin -r --name-status --no-renames > "$BC/diff_group.tmp" 2>/dev/null; then
      cat "$BC/diff_group.tmp" >> "$BC/new_diffs.txt" || return 1
    fi
  done < "$BC/new_parents.txt"
}

# describe(): for each open pull request's merge commit not described yet, one line of meta.tsv:
# merge, head, head commit time, number of changed paths, the path (when there is one), touches proofs/reductions/statements
describe() {
  # pick() already skips these exact PR + head pairs. Exclude them before
  # every shard fetches their merge commits. Keep open.txt intact for
  # publication, and leave historical batch receipts to the recovery rules.
  local reviewed="$BC/reviewed.tsv" recheck="$BC/recheck.tsv" other="$BC/other_routes.tsv" exact="$BC/other_exact.tsv" heads="$BC/head_routes.tsv" report=""
  # A route is usable only for the same merge and submitted head. Its owner
  # still derives the full diff locally before selection: from the merge
  # commit, or from the head that describe_merge_heads proves for that merge.
  if [[ ( -s "$other" || -s "$exact" ) && ! -e "$BC/routes.logged" ]]; then report=1; fi
  [[ -r "$reviewed" ]] || reviewed=/dev/null
  [[ -r "$recheck" ]] || recheck=/dev/null
  [[ -r "$other" ]] || other=/dev/null
  [[ -r "$exact" ]] || exact=/dev/null
  [[ -r "$heads" ]] || heads=/dev/null
  # A pull request listed with its head for merge commit (no merge ref) is this shard's only when the census route
  # says so (column 4); the owner proves it again from the head (describe_heads) before anything is picked.
  awk -v report="$report" 'FILENAME == ARGV[1] {if (NF == 2 && $1 ~ /^[1-9][0-9]*$/ && length($2) == 40 && $2 ~ /^[0-9a-f]+$/) reviewed[$1, $2] = 1; next}
       FILENAME == ARGV[2] {if (NF >= 2 && $4 != "green") answered[$1, $2] = 1; next}
       FILENAME == ARGV[3] {seen[$1] = 1; next}
       FILENAME == ARGV[4] {elsewhere[$1, $2] = 1; next}
       FILENAME == ARGV[5] {routed[$1, $2, $3] = 1; next}
       FILENAME == ARGV[6] {if ($4 != "own") headed[$1, $2] = 1; next}
       FILENAME == ARGV[7] {if (NF == 3) delete answered[$1, $2]; next}
       !(($1, $2) in reviewed) && !(($1, $2) in answered) && !($3 in seen) {
         if (($3, $2) in elsewhere || ($1, $2, $3) in routed || ($2 == $3 && ($1, $2) in headed)) skipped++; else print
       }
       END {if (report) print "batch: left " skipped+0 " verified merge refs to their owning shards" > "/dev/stderr"}' \
    "$reviewed" "$BC/rej.tsv" "$BC/meta.tsv" "$other" "$exact" "$heads" "$recheck" "$BC/open.txt" > "$BC/new.txt"
  if [[ -n "$report" ]]; then touch "$BC/routes.logged"; fi
  describe_window
  describe_pending
}

DESCRIBE_MORE=0
# At most BATCH_DESCRIBE_MAX rows a pass, oldest pull requests first (open.txt is sorted by number), so a shard starts
# checking minutes after it starts instead of after describing every open pull request (9 Dec, run 48288171286: ~22,600
# merge refs per shard, the describe pass reached the job deadline 47 min in, one check per shard). The next pass (every
# 10 minutes, read_open_refs) takes the next rows; rows tried once wait until every row has had its turn, so rows that
# cannot be fetched never hold the window. 0: everything at once, as before.
describe_window() {
  # A single 400-ref fetch per window. Waiting for three fetches before pick()
  # consumed up to half of a 45-minute worker run on 13 Dec. Keep the same
  # oldest-first walk, continuing immediately when a window yields no pick.
  local max=${BATCH_DESCRIBE_MAX:-400} tried="$BC/describe_tried.txt"
  DESCRIBE_MORE=0
  [[ $max =~ ^[0-9]{1,6}$ ]] || max=400
  (( max > 0 )) && [[ -s $BC/new.txt ]] && (( $(wc -l < "$BC/new.txt") > max )) || return 0
  touch "$tried" || return 0
  awk 'FILENAME == ARGV[1] {t[$0] = 1; next} !(($1 " " $3) in t)' "$tried" "$BC/new.txt" > "$BC/new_window.txt" || return 0
  if [[ ! -s $BC/new_window.txt ]]; then   # every row had its turn: start the round again
    : > "$tried"; cp "$BC/new.txt" "$BC/new_window.txt" || return 0
  fi
  log "batch: describing the oldest $max of $(wc -l < "$BC/new_window.txt") open merge refs not tried yet this round"
  if (( $(wc -l < "$BC/new_window.txt") > max )); then DESCRIBE_MORE=1; fi
  head -n "$max" "$BC/new_window.txt" > "$BC/new.txt.w" && mv "$BC/new.txt.w" "$BC/new.txt" &&
    awk '{print $1 " " $3}' "$BC/new.txt" >> "$tried"
}

describe_pending() {
  [ -s "$BC/new.txt" ] || return 0
  # rows whose merge commit is their head (no merge ref): described from the head, never fetched as a merge
  if awk '$2 == $3 {found = 1} END {exit !found}' "$BC/new.txt"; then
    awk '$2 == $3 {print $1, $2}' "$BC/new.txt" > "$BC/new_heads.txt"
    awk '$2 != $3' "$BC/new.txt" > "$BC/new_merges.txt" && mv "$BC/new_merges.txt" "$BC/new.txt"
    describe_heads "$BC/new_heads.txt"
    [ -s "$BC/new.txt" ] || return 0
  fi
  # rows with a merge ref: from their heads where that is provably the same answer, merge commits only for the rest
  local rows="$BC/new.txt"
  if head_routes_on && describe_merge_heads; then
    rows="$BC/new_rest.txt"
    [ -s "$rows" ] || return 0
  fi
  # merge commits not held yet (refs are compared, not objects: asking a partial clone for a missing object fetches it)
  git -C "$WS" for-each-ref --format='%(refname:lstrip=3) %(objectname)' refs/oma/m/ > "$BC/fetched.txt"
  awk 'FILENAME == ARGV[1] {f[$1] = $2; next} f[$1] != $3' "$BC/fetched.txt" "$rows" > "$BC/missing.txt"
  if [[ $CMD == discover ]] || uses_pinned_refs; then
    fetch_batch_refs
  else
    local -a named=()
    mapfile -t named < <(awk '{print "+refs/pull/" $1 "/merge:refs/oma/m/" $1}' "$BC/missing.txt")
    local offset
    for (( offset=0; offset<${#named[@]}; offset+=100 )); do
      if past_deadline; then log "batch: deadline reached, $(( ${#named[@]} - offset )) merge refs left unfetched"; break; fi
      git -C "$WS" fetch -q --no-tags --depth 2 origin "${named[@]:offset:100}" 2>/dev/null || true
    done
  fi
  git -C "$WS" for-each-ref --format='%(refname:lstrip=3) %(objectname)' refs/oma/m/ > "$BC/fetched.txt"
  awk 'FILENAME == ARGV[1] {f[$1] = $2; next} f[$1] == $3 {print $3}' "$BC/fetched.txt" "$rows" > "$BC/new_m.txt"
  [ -s "$BC/new_m.txt" ] || return 0
  git -C "$WS" log --no-walk=unsorted --stdin --format='%H %P' < "$BC/new_m.txt" > "$BC/new_parents.txt" 2>/dev/null
  awk 'NF == 3 {print $3}' "$BC/new_parents.txt" | git -C "$WS" log --no-walk=unsorted --stdin --format='%H %ct' > "$BC/new_times.txt" 2>/dev/null
  awk 'NF == 3 {print $1, $2}' "$BC/new_parents.txt" | git -C "$WS" diff-tree --stdin -r --name-status --no-renames > "$BC/new_diffs.txt" 2>/dev/null || {
    retry_batch_diffs || return 0
  }
  python3 -I - "$BC" <<'PY' >> "$BC/meta.tsv"
import os, re, sys
bc = sys.argv[1]
parents = {}
for line in open(os.path.join(bc, "new_parents.txt")):
    p = line.split()
    if len(p) == 3:
        parents[p[0]] = p[2]
times = dict(l.split() for l in open(os.path.join(bc, "new_times.txt")) if len(l.split()) == 2)
paths, cur = {}, None
for line in open(os.path.join(bc, "new_diffs.txt")):
    line = line.rstrip("\n")
    if re.fullmatch(r"[0-9a-f]{40}( [0-9a-f]{40})*", line):
        cur = line.split()[0]; paths.setdefault(cur, [])
    elif cur and "\t" in line:
        paths[cur].append(line.split("\t")[-1])
for m, h in parents.items():
    if m not in paths or h not in times:
        continue
    ps = paths[m]
    touch = any(re.match(r"(proofs|reductions|statements)/", x) for x in ps)
    print("\t".join([m, h, times[h], str(len(ps)), ps[0] if len(ps) == 1 else "", "1" if touch else "0"]))
PY
}

read_open_refs() {
  git -C "$WS" ls-remote origin 'refs/pull/*/head' 'refs/pull/*/merge' > "$BC/refs.txt" 2>/dev/null || return 1
  # Census head routes (load_worker_routes): an open pull request with no merge ref at the routed head is listed with
  # its head in place of the merge commit. One with a merge ref, or whose head moved, is listed as before or not at all.
  local heads="$BC/head_routes.tsv"
  [[ -s $heads ]] && head_routes_on || heads=/dev/null
  awk 'FILENAME == ARGV[1] {r[$1] = $2; next}
       {split($2, a, "/"); if (a[4] == "head") h[a[3]] = $1; else m[a[3]] = $1}
       END {for (p in m) if (p in h) print p, h[p], m[p]
            for (p in r) if (!(p in m) && h[p] == r[p]) print p, r[p], r[p]}' \
    "$heads" "$BC/refs.txt" | sort -n > "$BC/open.txt"
}

# The owner's own pull requests with no merge ref: the head with its parent (depth 2), proved again here
# (tools/batch_heads.py) before pick() can see it. meta.tsv then holds the head in the merge column, so prepare()
# diffs the head against its parent (main's commit) and reads the file from the head, as it does from a merge commit.
# Not proved (or not fetched in time): no submission for this job; it waits for the next census or its merge ref.
describe_heads() {  # $1 rows "pr head"
  local main pr head path reason t
  fetch_heads "$1"
  main=$(git -C "$WS" rev-parse HEAD) && head_graph "$main" || { log "heads: main's commit graph unavailable"; return 0; }
  python3 -I "$WS/tools/batch_heads.py" describe "$WS" "$BC/graph.git" "$main" < "$1" > "$BC/heads_described.txt" || return 0
  while IFS=$'\t' read -r pr head path reason _; do
    t=$(git --no-lazy-fetch -C "$WS" log -1 --format=%ct "$head" 2>/dev/null) || t=0
    if [[ $path == - ]]; then
      printf '%s\t%s\t%s\t0\t\t0\n' "$head" "$head" "$t"
      log "#$pr ${head:0:10}: no merge ref and not described from its head ($reason)" >&2
    else
      printf '%s\t%s\t%s\t1\t%s\t1\n' "$head" "$head" "$t" "$path"
    fi
  done < "$BC/heads_described.txt" >> "$BC/meta.tsv"
}

# Census: the open pull requests GitHub gave no merge ref, described from their heads (batch_heads.py open, then
# describe), newest first, each head once: the answers travel to the next census in its artifact (heads.tsv).
discover_heads() {  # $1 answered heads, $2 previous head cache, $3 head cache out, $4 routes out (pr, head, file)
  local done="$1" previous="$2" cache="$3" routes="$4" main
  local -a rows=()
  python3 -I "$WS/tools/batch_heads.py" open "$BC/refs.txt" "${REPO:-${GITHUB_REPOSITORY:-}}" > "$BC/heads_open.txt" || return 1
  # oldest first: when the time budget runs out, the earliest filings have been described (filing order, as the
  # merge-ref path keeps it); the listing itself is newest first so it can stop at the old PRs that have merge refs
  awk 'FILENAME == ARGV[1] {if (NF < 4 || $4 == "failed") answered[$1, $2] = 1; next} !(($1, $2) in answered)' "$done" "$BC/heads_open.txt" | sort -n -k1,1 > "$BC/heads_all.txt"
  # (heads the previous census answered first (no fetch: they are described again from the cache whatever the time
  # left), then the others, oldest first, while HEAD_DEADLINE allows)
  awk 'FILENAME == ARGV[1] {c[$1] = 1; next} ($2 in c)' "$previous" "$BC/heads_all.txt" > "$BC/heads_cached.txt"
  awk 'FILENAME == ARGV[1] {c[$1] = 1; next} !($2 in c)' "$previous" "$BC/heads_all.txt" > "$BC/heads_todo.txt"
  # main after the listing: whatever merge GitHub computes for these heads has main at least this new as first parent
  local mt; mt=$(cut_secs "$(fetch_deadline)" 120); (( mt > 0 )) || { log "heads: no time left to fetch main"; return 1; }
  timeout -k 5 "$mt" git -C "$WS" fetch -q --no-tags --depth 1 --filter=blob:none origin +refs/heads/main:refs/oma/main 2>/dev/null &&
    main=$(git -C "$WS" rev-parse refs/oma/main) && head_graph "$main" || return 1
  log "heads: $(wc -l < "$BC/heads_open.txt") open pull requests without a merge ref, $(wc -l < "$BC/heads_cached.txt") answered before, $(wc -l < "$BC/heads_todo.txt") unanswered"
  while mapfile -t -n 400 rows && (( ${#rows[@]} )); do
    printf '%s\n' "${rows[@]}" > "$BC/heads_chunk.txt"
    python3 -I "$WS/tools/batch_heads.py" describe "$WS" "$BC/graph.git" "$main" "$previous" < "$BC/heads_chunk.txt" > "$BC/heads_out.txt" || continue
    awk -F'\t' '$3 != "-" {print $1 "\t" $2 "\t" $3}' "$BC/heads_out.txt" >> "$routes"
    awk -F'\t' '$5 != "" {print $2 "\t" $5 "\t" $3}' "$BC/heads_out.txt" >> "$cache"
  done < "$BC/heads_cached.txt"
  # cached heads need no objects; the others in chunks (no blobs: only the owner reads the file)
  while (( ${HEAD_DEADLINE:-0} == 0 || $(time_left "${HEAD_DEADLINE:-0}") > 0 )) && mapfile -t -n 400 rows && (( ${#rows[@]} )); do
    printf '%s\n' "${rows[@]}" > "$BC/heads_chunk.txt"
    awk 'FILENAME == ARGV[1] {c[$1] = 1; next} !($2 in c)' "$previous" "$BC/heads_chunk.txt" > "$BC/heads_fetch.txt"
    fetch_heads "$BC/heads_fetch.txt" --filter=blob:none
    python3 -I "$WS/tools/batch_heads.py" describe "$WS" "$BC/graph.git" "$main" "$previous" < "$BC/heads_chunk.txt" > "$BC/heads_out.txt" || continue
    awk -F'\t' '$3 != "-" {print $1 "\t" $2 "\t" $3}' "$BC/heads_out.txt" >> "$routes"
    awk -F'\t' '$5 != "" {print $2 "\t" $5 "\t" $3}' "$BC/heads_out.txt" >> "$cache"
  done < "$BC/heads_todo.txt"
  log "heads: $(wc -l < "$routes") described from their head"
}

# Make the expensive first pass once while the census reads individual runs.
# Workers still use their own current ref listing and verify each local pick;
# missing or stale routes leave the existing discovery path available.
discover() {  # $1 historical routes, $2 answered heads, $3 previous discovery, $4 output
  local historical="$1" done="$2" previous="$3" output="$4"
  read_open_refs || return 1
  # (the exact routes first: the previous census's, still open, into the output at once, then the new ones, up to
  # BATCH_DEADLINE; the heads after them, so a census that stops the discovery (tools/batch_census.sh) still publishes
  # every exact route found. 10-11 Dec: heads first, then stopped, it published none)
  python3 -I "$WS/tools/batch_routes.py" known "$historical" "$BC/known.tsv" || return 1
  python3 -I "$WS/tools/batch_routes.py" filter-exact "$previous" "$BC/previous.tsv" "$BC/open.txt" || return 1
  cat "$BC/previous.tsv" >> "$output" || return 1
  awk 'FILENAME == ARGV[1] {known[$1, $2] = 1; next}
       FILENAME == ARGV[2] {routed[$1, $2, $3] = 1; next}
       FILENAME == ARGV[3] {answered[$1, $2] = 1; next}
       !(($3, $2) in known) && !(($1, $2, $3) in routed) && !(($1, $2) in answered)' \
    "$BC/known.tsv" "$BC/previous.tsv" "$done" "$BC/open.txt" > "$BC/pending.txt" || return 1
  log "discovery: $(wc -l < "$BC/pending.txt") unknown revisions, $(wc -l < "$BC/previous.tsv") exact routes reused"
  # (with a deadline (the census's wait): the exact routes get DISCOVERY_EXACT_SHARE percent (60) of the time left, the
  # heads the rest (at most HEAD_BUDGET), so neither starves the other)
  local -a refs; local full_dl=${BATCH_DEADLINE:-0} share=${DISCOVERY_EXACT_SHARE:-60} BATCH_DEADLINE=${BATCH_DEADLINE:-0}
  [[ $share =~ ^[0-9]{1,2}$|^100$ ]] || share=60
  if (( full_dl > 0 )); then BATCH_DEADLINE=$(( $(date -u +%s) + $(time_left "$full_dl") * 10#$share / 100 )); fi
  while ! past_deadline && mapfile -t -n 400 refs && (( ${#refs[@]} )); do
    printf '%s\n' "${refs[@]}" > "$BC/new.txt"
    : > "$BC/meta.tsv"
    describe_pending
    python3 -I "$WS/tools/batch_routes.py" publish-exact "$BC/new.txt" "$BC/meta.tsv" >> "$output"
  done < "$BC/pending.txt"
  log "discovery: $(wc -l < "$output") exact routes ready"
  BATCH_DEADLINE=$full_dl
  if [[ -n ${HEAD_ROUTES_OUT:-} ]] && head_routes_on; then
    local hd=$(( $(date -u +%s) + ${HEAD_BUDGET:-300} ))
    (( full_dl > 0 && full_dl < hd )) && hd=$full_dl
    if (( hd - $(date -u +%s) < 30 )); then log "heads: under 30 s left: not described this time (the cached answers are kept)"
    else
      HEAD_DEADLINE=$hd discover_heads "$done" "${HEAD_CACHE:-/dev/null}" \
        "${HEAD_CACHE_OUT:-/dev/null}" "$HEAD_ROUTES_OUT" || log "heads: not described this time"
    fi
  fi
}

# pick(): the next pull request for this shard, or nothing
pick() {  # $1 pick counter
  printf '%s\n' "${LANE_ITEM[@]}" | awk 'NF {print $1}' > "$BC/running.txt"
  python3 -I - "$BC" "$SHARD" "$SHARDS" "$1" <<'PY'
import calendar, os, re, sys, time, zlib
bc, shard, shards, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
def rows(name, k, active=None):
    path = os.path.join(bc, name)
    if os.path.exists(path):
        with open(path, errors="replace") as source:
            for line in source:
                if active is not None and "\t" in line and line.partition("\t")[0] not in active:
                    continue
                fields = line.rstrip("\n").split("\t") if "\t" in line else line.split()
                if len(fields) >= k:
                    yield fields
opened = [r for r in rows("open.txt", 3) if len(r) == 3 and r[0].isascii() and r[0].isdigit() and len(r[0]) <= 10]
active = {r[0] for r in opened}
meta = {r[0]: r for r in rows("meta.tsv", 4) if len(r) == 6 and r[2].isascii() and r[2].isdigit() and len(r[2]) <= 12}
recheck = {tuple(r) for r in rows("recheck.tsv", 3, active) if len(r) == 3}
recheck_heads = {tuple(r[:2]) for r in recheck}
sys.path.insert(0, os.path.join(os.environ["WS"], "tools"))
from batch_routes import latest_answers
answered = latest_answers(bc, active)
done = set(answered)
done.update((p, h) for p, h, *fields in rows("rej.tsv", 2, active) if fields[-1:] != ["green"])
for p, h, stamp in recheck:
    if (p, h) in answered and str(answered[p, h][0]) == stamp:
        done.discard((p, h))
receipt = re.compile(r"[1-9][0-9]*\t[0-9a-f]{40}\n")
reviewed = set()
if os.path.isfile(os.path.join(bc, "reviewed.tsv")):
    with open(os.path.join(bc, "reviewed.tsv"), errors="replace") as source:
        reviewed = {tuple(line.split()) for line in source if receipt.fullmatch(line)}
done.update(reviewed)
running = {r[0] for r in rows("running.txt", 1)}
deferred = {tuple(r[:2]) for r in rows("deferred.tsv", 2)}
now = int(time.time())
groups = {}
unreported = {}
resolved = []
for p, h, m in opened:
    d = meta.get(m)
    known = d and d[1] == h and d[5] == "1"
    if not known or (p, h) in done:
        if (p, h) in answered and (p, h) not in reviewed:
            stamp, mark = answered[p, h]
            # Prefer the verified current diff. The stored path protects a
            # pending proof even while a refreshed merge ref is undescribed.
            key = d[4] if known and d[3] == "1" else mark
            if mark in ("green", "fault") and key.startswith("proofs/"):
                resolved.append(f"{p}\t{h}\t{stamp}\t{key}\n")
            if not mark:  # Older workers supplied no status. Require a receipt snapshot.
                if not reviewed or not known:
                    continue
            elif mark == "failed" or not key.startswith("proofs/"):
                continue
            pr = int(p)
            unreported[key] = min(pr, unreported.get(key, pr))
        continue
    key = d[4] if d[3] == "1" else "#" + p
    if zlib.crc32(key.encode()) % shards != shard:
        continue
    groups.setdefault(key, []).append((int(p), h, m, int(d[2])))
# Once an individual check's path is verified, keep it across merge-ref
# refreshes and publication. Preserve the original recovery clock.
if resolved:
    with open(os.path.join(bc, "done.tsv"), "a") as sink:
        sink.writelines(resolved)
cands = []
for key, items in groups.items():
    if any(str(i[0]) in running for i in items):
        continue   # one check per file at a time
    items.sort()
    p, h, m, _ = items[0]
    if (str(p), h) in deferred:
        continue   # an uncertain first filing still holds its place
    if key in unreported and unreported[key] < p:
        continue   # an earlier filing answered here still waits for its verdict: it keeps its place
    cands.append((max(i[3] for i in items), p, h, m))
def settled(pool):
    # Heads committed 15 minutes before the census: check-proof has had time to answer them, and the census lists
    # its answers (rej.tsv), so what is left among them has no verdict at all. A newer head is usually one that
    # check-proof is answering right now (30 Nov: every fresh pick of a shard was a fork PR checked by check-proof
    # within minutes, while 4,000 PRs whose check-proof run never started waited 13 hours).
    try:
        with open(os.path.join(os.environ.get("BATCH_CENSUS", "/mnt/oma/census"), "cursor")) as source:
            limit = calendar.timegm(time.strptime(source.read().strip(), "%Y-%m-%dT%H:%M:%SZ")) - 900
    except (OSError, ValueError, OverflowError):
        return pool
    return [c for c in pool if c[0] <= limit] or pool
if cands:
    # One pick in three: the group with the freshest head (a new submission answered in minutes); one in three: the
    # freshest among heads the census could already see; one in three: the oldest pull request (filing order).
    c = min(cands, key=lambda c: c[1]) if n % 3 == 2 else max(settled(cands) if n % 3 == 1 else cands, key=lambda c: (c[0], -c[1]))
    # Prefer fresh work on another file while a result waits for the merger.
    # Preserve the oldest turn, explicit recovery, and the fallback when every
    # remaining file is waiting. Hints never change verdicts or filing order.
    if n % 3 != 2:
        try:
            with open(os.path.join(os.environ.get("BATCH_CENSUS", "/mnt/oma/census"), "green-queue.tsv")) as source:
                age = now - int(source.readline())
                green = {tuple(line.split()) for line in source} if 0 <= age < 7200 else set()
        except (OSError, ValueError):
            green = set()
        def awaiting_merge(item):
            _, pr, head, _ = item
            revision = str(pr), head
            return revision not in recheck_heads and revision in green
        if awaiting_merge(c):
            preferred = max((item for item in cands if not awaiting_merge(item)),
                            key=lambda item: (item[0], -item[1]), default=c)
            if preferred != c:
                print(f"batch: chose PR #{preferred[1]} while #{c[1]} waits for the merger", file=sys.stderr)
            c = preferred
    print(c[1], c[2], c[3])
PY
}

# ---- the worker loop -------------------------------------------------------------------------------------------------
# A trusted instruction names exactly one Actions run and shard. Extra admissions
# require a recent successful main refresh, the ordinary two capped lanes and room
# on this runner. Expiry and rollback drain existing checks in place.
read_extra_lane() {
  EXTRA_UNTIL=0
  [[ $LANES == 2 && ${CHECK_MEM:-} == 6G && ${GITHUB_RUN_ATTEMPT:-} == 1 && ${GITHUB_RUN_ID:-} =~ ^[1-9][0-9]*$ ]] || return 0
  local run shard until rest
  if read -r run shard until rest < <(git -C "$WS" show HEAD:.github/batch-extra-lane 2>/dev/null) &&
      [[ $run == "$GITHUB_RUN_ID" && $shard == "$SHARD" && -z $rest && $until =~ ^[1-9][0-9]{9}$ ]]; then
    EXTRA_UNTIL=$until
  fi
}

# A batch can spend 45 minutes checking after the census. Fetch a later
# merger checkpoint in a separate Git directory so this read cannot move
# the worker's main checkout or contend for its shallow-clone lock.
refresh_reviewed_heads() {
  local cache="$BC/receipt-refresh.git" url source="$BC/new-reviewed.tsv"
  url=$(git -C "$WS" remote get-url origin) &&
    git init -q --bare "$cache" &&
    GIT_TERMINAL_PROMPT=0 timeout 20 git -C "$cache" fetch -q --depth=1 --no-tags "$url" refs/heads/merger-state || return 1
  git -C "$cache" cat-file blob FETCH_HEAD:done.list |
    LC_ALL=C sed -nE 's/^pr\.([1-9][0-9]*)\.([0-9a-f]{40})$/\1\t\2/p' > "$source" || return 1
  [[ -s "$source" ]] || return 1
  local previous="$BC/reviewed.tsv"
  [[ -f "$previous" ]] || previous=/dev/null
  LC_ALL=C sort -u "$previous" "$source" > "$BC/reviewed.tmp" &&
    mv "$BC/reviewed.tmp" "$BC/reviewed.tsv" || return 1
  log "batch: refreshed exact merger receipts from $(git -C "$cache" rev-parse FETCH_HEAD)"
}

refresh_worker_main() {
  EXTRA_UNTIL=0
  git -C "$WS" fetch -q --depth 1 origin main 2>/dev/null && git -C "$WS" checkout -q -f FETCH_HEAD 2>/dev/null || return 1
  LAST_MAIN=$(date -u +%s)
  read_extra_lane
}

extra_lane_ready() {
  local now=$1 lane
  (( now < EXTRA_UNTIL && now >= LAST_MAIN && now - LAST_MAIN < 150 )) || return 1
  for lane in "${!LANE_PID[@]}"; do
    [[ -f "$BC/w$lane/memory-capped" ]] || return 1
  done
  [[ -f "$BC/cap.ok" && ! -e "$BC/cap.no" ]] &&
    awk '/^MemTotal:/ {total=$2} /^MemAvailable:/ {avail=$2}
         END {exit !(total >= 15*1024*1024 && avail >= 4*1024*1024)}' /proc/meminfo &&
    df -Pk "$BC" | awk 'NR==2 {free=$4} END {exit !(free >= 2*1024*1024)}'
}

gap_head_eligible() {  # PR number, exact head
  # During a history gap, use a complete exact-head read. A single page is
  # enough for ordinary heads. Defer errors, oversized results and active
  # individual checks. A different PR with the same SHA is a different filing.
  local response
  [[ "$1" =~ ^[1-9][0-9]*$ && "$2" =~ ^[0-9a-f]{40}$ ]] || return 1
  response=$(timeout 15 gh api "repos/$GITHUB_REPOSITORY/actions/workflows/check-proof.yml/runs?head_sha=$2&per_page=100") || return 1
  jq -e --arg title "check-proof #$1" --arg head "$2" '
    (.workflow_runs | type == "array") and (.total_count == (.workflow_runs | length)) and
    all(.workflow_runs[];
      .head_sha == $head and (.display_title | test("^check-proof #[1-9][0-9]*$")) and
      (.display_title != $title or
        (.status == "completed" and (.conclusion | IN("action_required", "cancelled", "skipped", "neutral", "stale", "timed_out")))))
  ' <<< "$response" > /dev/null
}

early_inputs() {  # Accepted standalone proofs only. Merged library inputs can change while the census runs.
  local W="$1" project trusted lint
  jq -e '.ok and .type == "proof" and (.imports == "Mathlib" or (.imports | startswith("FormalConjectures.")))' \
    "$W/lint.json" >/dev/null 2>&1 || return 1
  project=$(git -C "$OMA_FC" rev-parse HEAD) || return 1
  trusted=$(git -C "$WS" rev-parse HEAD:tools HEAD:data) || return 1
  lint=$(git -C "$WS" hash-object "$W/lint.json") || return 1
  printf '%s\n' "$project" "$trusted" "$lint" | git -C "$WS" hash-object --stdin
}

early_check() {  # seed directory, provisional output directory
  local seed="$1" output="$2" W="$BC/provisional" P H M F key t
  [[ $SHARD == 0 ]] || return 1
  mkdir -p "$output" || return 1
  touch "$BC/meta.tsv" || return 1
  read_open_refs || return 1
  python3 -I "$WS/tools/batch_routes.py" early "$seed" "$BC/open.txt" "$WS/data/catalog.json" "$SHARDS" \
    > "$BC/early.txt" || return 1
  cut -d' ' -f1-3 "$BC/early.txt" > "$BC/new.txt" || return 1
  describe_pending
  log "early shard 0: checking up to $(wc -l < "$BC/early.txt") candidates"
  while read -r P H M F; do
    if past_deadline; then break; fi
    # A previous route only suggests a candidate. The fetched merge and its
    # complete local diff must agree before any check is started.
    awk -F '\t' -v m="$M" -v h="$H" -v f="$F" \
      '$1 == m && $2 == h && $4 == 1 && $5 == f && $6 == 1 {found=1} END {exit !found}' "$BC/meta.tsv" || continue
    if prepare "$W" "$P" "$M"; then continue; fi
    key=$(early_inputs "$W") || continue
    log "early shard 0: starting #$P ${H:0:10}"
    sandbox "$W"
    t=$(check_times "$W") && log "early shard 0: #$P ${H:0:10} $t"
    t=$(check_tail "$W") && log "early shard 0: #$P ${H:0:10} $t"
    if jq -e --arg head "$H" --arg merge "$M" --arg inputs "$key" --arg file "$F" \
         'select(.verdict == "accepted" and .ok and .file == $file) | {head: $head, merge: $merge, inputs: $inputs, result: .}' \
         "$W/verdict.json" > "$W/provisional.json" && mv "$W/provisional.json" "$output/$P.json"; then
      log "early shard 0: saved provisional acceptance for #$P ${H:0:10}"
    fi
  done < "$BC/early.txt"
}

reuse_early_check() {  # work dir, PR, head, merge, whether census history is partial
  local W="$1" P="$2" H="$3" M="$4" key
  local receipt="${BATCH_EARLY_RESULTS:-/mnt/oma/early-results}/$P.json"
  [[ $SHARD == 0 && -f "$receipt" ]] || return 1
  key=$(early_inputs "$W") || return 1
  jq -e --arg head "$H" --arg merge "$M" --arg inputs "$key" --arg file "$(<"$W/file")" \
    'select(.head == $head and .merge == $merge and .inputs == $inputs and
            .result.verdict == "accepted" and .result.ok == true and .result.file == $file) | .result' \
    "$receipt" > "$W/early.json" 2>/dev/null || return 1
  if (( $5 )) && ! gap_head_eligible "$P" "$H"; then return 1; fi
  mv "$W/early.json" "$W/verdict.json" || return 1
  log "early shard 0: reused acceptance for #$P ${H:0:10}"
}

worker() {
  declare -A LANE_ITEM=() LANE_PID=() LANE_T0=()
  local LAST_MAIN=0 LAST_MAIN_ATTEMPT=0 LAST_REFS=0 EXTRA_UNTIL=0 L PICKS=0 active occupied
  local receipt_refresh_at=0 degraded=0 probes_left=0
  if [[ -e "${BATCH_CENSUS:-/mnt/oma/census}/rejection-gaps.tsv" ]]; then
    degraded=1
    # Four lookups per shard per wave bound the extra load on GitHub. After them the shard goes on checking without a
    # lookup (30 Nov: stopping there held each shard to 4 checks per wave while 502s left a gap in nearly every
    # census); at worst it checks again a head check-proof already rejected, and the merger gives one verdict per head.
    if [[ -n "${GH_TOKEN:-}" && -n "${GITHUB_REPOSITORY:-}" ]]; then probes_left=4; fi
    : > "$BC/deferred.tsv"
    log "batch: incomplete individual history; exact-head lookups for the first $probes_left picks on this shard"
  fi
  if (( SHARDS == 64 && SHARD >= 40 && SHARD < 48 )); then
    receipt_refresh_at=$(( $(date -u +%s) + 900 ))
  fi
  local -a SOLO=()
  local -A LANE_OVERLAP=() SHARED_EXTRA=()
  touch "$BC/meta.tsv" "$BC/rej.tsv"
  load_worker_routes
  log "worker: shard $SHARD of $SHARDS, $LANES lanes; $(wc -l < "$BC/done.tsv") heads answered by this checker and $(wc -l < "$BC/rej.tsv") rejected by check-proof are not checked again"
  busy() { local n=0 l; for l in "${!LANE_PID[@]}"; do n=$((n + 1)); done; echo "$n"; }
  finish() {  # $1 lane: its check ended
    local L="$1" P H M W="$BC/w$1" t; read -r P H M <<< "${LANE_ITEM[$1]}"
    t=$(check_times "$W") && log "#$P ${H:0:10} $t"
    t=$(check_tail "$W") && log "#$P ${H:0:10} $t"
    if { [[ -n ${SHARED_EXTRA[$L]:-} ]] && ! jq -e '.verdict == "accepted"' "$W/verdict.json" >/dev/null 2>&1; } ||
        { (( LANES > 1 )) && needs_solo_retry "$W" "${LANE_OVERLAP[$L]:-0}"; }; then
      SOLO+=("$P $H $M")
      log "#$P ${H:0:10}: checking again alone, at the memory limit of a check alone"
    else
      record "$W" "$P" "$M" "$H"
      log "#$P checked in $(( $(date -u +%s) - ${LANE_T0[$1]:-0} )) s"
    fi
    unset "LANE_ITEM[$1]" "LANE_PID[$1]" "LANE_T0[$1]" "LANE_OVERLAP[$1]" "SHARED_EXTRA[$1]"
  }
  while :; do
    # collect the lanes whose check ended
    for L in "${!LANE_PID[@]}"; do kill -0 "${LANE_PID[$L]}" 2>/dev/null || { wait "${LANE_PID[$L]}" 2>/dev/null; finish "$L"; }; done
    if [ "$(date -u +%s)" -ge "$BATCH_DEADLINE" ] || [ -e "$BC/stop" ]; then
      [ "$(busy)" = 0 ] && break; sleep 2; continue
    fi
    if (( receipt_refresh_at && EPOCHSECONDS >= receipt_refresh_at )); then
      receipt_refresh_at=0
      (refresh_reviewed_heads || log "batch: keeping the census receipts") &
    fi
    # a check to repeat alone: wait until the runner is free, then run it in the foreground
    if (( ${#SOLO[@]} )); then
      [ "$(busy)" = 0 ] || { sleep 2; continue; }
      local P H M; read -r P H M <<< "${SOLO[0]}"; SOLO=("${SOLO[@]:1}")
      local T0; T0=$(date -u +%s)
      LANE_ITEM[0]="$P $H $M"
      prepare "$BC/w0" "$P" "$M" || BATCH_REMOTE=0 CHECK_MEM=$(alone_mem) sandbox "$BC/w0"
      local t; t=$(check_times "$BC/w0") && log "#$P ${H:0:10} $t"
      t=$(check_tail "$BC/w0") && log "#$P ${H:0:10} $t"
      record "$BC/w0" "$P" "$M" "$H"; unset "LANE_ITEM[0]"
      log "#$P checked alone in $(( $(date -u +%s) - T0 )) s"; continue
    fi
    local NOW limit=$LANES
    NOW=$(date -u +%s)
    occupied=$(busy)
    if (( occupied >= LANES )); then
      if (( occupied == LANES )) && extra_lane_ready "$NOW"; then limit=3
      else sleep 2; continue; fi
    fi
    # Space periodic attempts even when Git fails. LAST_MAIN tracks successful refreshes for extra lanes.
    if (( NOW - LAST_MAIN >= 120 && NOW - LAST_MAIN_ATTEMPT >= 120 )); then
      LAST_MAIN_ATTEMPT=$NOW
      refresh_worker_main || true
    fi
    # open pull requests (GitHub keeps refs/pull/<n>/merge only while a pull request is open and mergeable), at most
    # every 10 minutes: each listing is ~220k refs (~14 MB) per shard. 1 Dec: 15 s made ~70 full listings a minute,
    # 60 s still ~64 with every shard running, while GitHub was failing and ~20 pull requests an hour were opened.
    if [ $(( NOW - LAST_REFS )) -ge 600 ]; then
      if read_open_refs; then describe; fi
      LAST_REFS=$(date -u +%s)   # after the pass: a long describe is still followed by a full checking interval
    fi
    local PICK P H M
    PICK=$(pick "$PICKS")
    if [ -z "$PICK" ]; then
      # rows of this round not described yet (describe_window): the next window now, from the same listing
      if (( DESCRIBE_MORE )); then describe; continue; fi
      if (( degraded )) && [ "$(busy)" = 0 ]; then break; fi
      sleep 5; continue
    fi
    PICKS=$(( PICKS + 1 ))
    read -r P H M <<< "$PICK"
    if (( degraded && probes_left == 0 )); then
      if (( degraded == 1 )); then degraded=2; log "batch: exact-head lookups used up; checking without them"; fi
    elif (( degraded )); then
      probes_left=$(( probes_left - 1 ))
      if ! gap_head_eligible "$P" "$H"; then
        printf '%s\t%s\n' "$P" "$H" >> "$BC/deferred.tsv"
        log "#$P ${H:0:10}: eligibility unconfirmed during the census gap"
        continue
      fi
      if past_deadline || [[ -e "$BC/stop" ]]; then continue; fi
    fi
    # a free lane
    for L in $(seq 1 "$limit"); do [ -z "${LANE_PID[$L]:-}" ] && break; done
    LANE_T0[$L]=$(date -u +%s); LANE_ITEM[$L]="$P $H $M"
    if prepare "$BC/w$L" "$P" "$M"; then
      record "$BC/w$L" "$P" "$M" "$H"
      log "#$P decided before compiling"; unset "LANE_ITEM[$L]" "LANE_T0[$L]"; continue
    fi
    # Selection used the current census, complete local diffs and the normal
    # filing order. The provisional artifact cannot add new picks or receipts.
    # Nothing is compiled here, so no check times line: early_check logged the check's own when it ran it.
    if reuse_early_check "$BC/w$L" "$P" "$H" "$M" "$degraded"; then
      record "$BC/w$L" "$P" "$M" "$H"
      unset "LANE_ITEM[$L]" "LANE_T0[$L]"
      continue
    fi
    if (( limit > LANES )) && ! extra_lane_ready "$(date -u +%s)"; then
      unset "LANE_ITEM[$L]" "LANE_T0[$L]"; continue
    fi
    for active in "${!LANE_PID[@]}"; do
      if kill -0 "${LANE_PID[$active]}" 2>/dev/null; then
        LANE_OVERLAP[$active]=1
        LANE_OVERLAP[$L]=1
      fi
    done
    if (( L == 3 && LANES == 2 )); then
      for active in "${!LANE_PID[@]}" "$L"; do SHARED_EXTRA[$active]=1; done
      log "#$P starting extra lane at 2G"
      CHECK_MEM=2G sandbox "$BC/w$L" require-cap &
    elif [[ $LANES == 2 && -n ${LANE_PID[3]:-} ]]; then
      SHARED_EXTRA[$L]=1
      sandbox "$BC/w$L" require-cap &
    else
      sandbox "$BC/w$L" &
    fi
    LANE_PID[$L]=$!
  done
  log "worker: stopped"
  touch "$BC/worker.done"
}

# ---- publishing ------------------------------------------------------------------------------------------------------
# pub/verdicts.jsonl: every verdict of the last 3 hours (this job's and the ones it inherited), so a merger that was
# slow to read one round still finds them in the next; pub/done.tsv: what the next job of this shard must not redo.
publish_now() {
  python3 -I - "$BC" <<'PY'
import json, os, sys, time
bc = sys.argv[1]; now = time.time(); keep = []; n = 0
for line in open(os.path.join(bc, "verdicts.jsonl"), encoding="utf-8"):
    if not line.endswith("\n"):
        break   # being written: the next round takes it
    n += 1
    try:
        d = json.loads(line)
    except Exception:
        continue
    if now - d.get("t", 0) <= 10800:
        keep.append(line)
open(os.path.join(bc, "pub", "verdicts.jsonl"), "w", encoding="utf-8").writelines(keep)
# heads answered, kept while their pull request is open (a rejected one can stay open for days)
openp = None
if os.path.exists(os.path.join(bc, "open.txt")):
    openp = {l.split()[0] for l in open(os.path.join(bc, "open.txt")) if l.split()}
sys.path.insert(0, os.path.join(os.environ["WS"], "tools"))
from batch_routes import latest_answers
rows = latest_answers(bc, openp or None)
with open(os.path.join(bc, "pub", "done.tsv"), "w") as f:
    for (pr, head), (stamp, mark) in rows.items():
        f.write(f"{pr}\t{head}\t{stamp}" + ("\t" + mark if mark else "") + "\n")
open(os.path.join(bc, "published.count"), "w").write("%d\n" % n)
PY
  # Each producer shares only its part of the verified file map. The next
  # census already downloads this artifact for the verdicts and receipts.
  if [[ -f "$BC/meta.tsv" && -f "$WS/tools/batch_routes.py" ]]; then
    python3 -I "$WS/tools/batch_routes.py" publish "$BC/meta.tsv" "$BC/pub/routes.tsv" "$SHARD" "$SHARDS" || rm -f "$BC/pub/routes.tsv"
  fi
  [ -n "${GITHUB_ENV:-}" ] && echo "BV_CHANGED=1" >> "$GITHUB_ENV"
  log "published $(wc -l < "$BC/pub/verdicts.jsonl") verdicts"
}
publish() {  # one round: new verdicts go out at most once a minute; a round waits at most PUBLISH_WAIT seconds
  [ -n "${GITHUB_ENV:-}" ] && echo "BV_CHANGED=0" >> "$GITHUB_ENV"
  local START; START=$(date -u +%s)
  while :; do
    local N P NOW LASTP; N=$(wc -l < "$BC/verdicts.jsonl"); P=$(cat "$BC/published.count" 2>/dev/null || echo 0)
    NOW=$(date -u +%s); LASTP=$(stat -c %Y "$BC/published.count" 2>/dev/null || echo 0)
    if [ "$N" -gt "$P" ] && { [ $(( NOW - LASTP )) -ge "${PUBLISH_EVERY:-60}" ] || [ -e "$BC/worker.done" ] || [ $(( NOW - START )) -ge "${PUBLISH_WAIT:-120}" ]; }; then
      publish_now; break
    fi
    if [ -e "$BC/worker.done" ] || [ $(( NOW - START )) -ge "${PUBLISH_WAIT:-120}" ]; then break; fi
    sleep 5
  done
  tail -n 3 "$BC/worker.log" 2>/dev/null || true
  # what killed shards before: memory and disk, visible in every round's log
  echo "mem: $(free -m | awk '/^Mem:/ {print $3 " MB used, " $7 " MB available"}') · disk: $(df -h /mnt 2>/dev/null | awk 'NR==2 {print $4 " free on /mnt"}'), $(df -h / | awk 'NR==2 {print $4 " free on /"}')"
}
stop() {
  touch "$BC/stop"
  local I; for I in $(seq 1 "${STOP_WAIT:-600}"); do [ -e "$BC/worker.done" ] && break; sleep 1; done
  publish_now
  echo "--- worker log (last 40 lines)"; tail -n 40 "$BC/worker.log" 2>/dev/null || true
}

once() {  # $1 PR
  local P="$1" M H
  git -C "$WS" fetch -q --no-tags --depth 2 origin "+refs/pull/$P/merge:refs/oma/m/$P" || { echo "no merge ref for #$P" >&2; return 1; }
  M=$(git -C "$WS" rev-parse "refs/oma/m/$P"); H=$(git -C "$WS" rev-parse "$M^2")
  prepare "$BC/w0" "$P" "$M" || sandbox "$BC/w0"
  check_times "$BC/w0" >&2; check_tail "$BC/w0" >&2
  python3 -I -c 'import json,sys;d=json.load(open(sys.argv[1]));d.pop("log",None);print(json.dumps(d))' "$BC/w0/verdict.json"
}

# One commit's single added file through the same check (tools/batch_pr.sh: each file of a [batch] pull request, as a
# commit of main plus that file). $2 work dir, $3 PR, $4 commit. Prints the verdict without its log.
commit_check() {
  local W="$1" P="$2" C="$3"
  prepare "$W" "$P" "$C" || sandbox "$W"
  check_times "$W" >&2; check_tail "$W" >&2
  python3 -I -c 'import json,sys;d=json.load(open(sys.argv[1]));d.pop("log",None);print(json.dumps(d))' "$W/verdict.json"
}

case "$CMD" in
  worker) worker ;;
  commit) commit_check "${2:?work dir}" "${3:?pull request number}" "${4:?commit}" ;;
  early) early_check "$2" "$3" ;;
  discover) discover "$2" "$3" "$4" "$5" ;;
  once) once "${2:?pull request number}" ;;
  publish) publish ;;
  stop) stop ;;
  *) echo "usage: batch_check.sh worker|early <seed> <output>|publish|stop|once <pr>|commit <dir> <pr> <commit>" >&2; exit 2 ;;
esac
