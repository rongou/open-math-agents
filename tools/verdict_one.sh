#!/usr/bin/env bash
# Verdict for one finished check-proof run (trusted: never runs pull request code). Extracted unchanged from
# verdict.yml so the merger loop (backlog.yml) and verdict.yml share it.
# Needs: GH_TOKEN REPO RUN_URL RUN_ID RUN_ATTEMPT HEAD_SHA [OMA_SITE]; the current directory holds artifact/ (the run's
# verdict artifact) and base/ (main, with tools/ and data/).
set -euo pipefail
# The pre-path watchdog (below) must find every process a read starts, also one whose parent dies: run as a child
# subreaper (Linux), so such an orphan becomes this worker's child, not init's, and stays among its descendants.
# The setting survives exec; the pid stays the same. Without python3 or prctl it runs as before.
if [[ -z ${PREPATH_SUBREAPER:-} && ${OMA_ORDER_MODE:-} =~ ^(use|settle)$ && ${MERGER_PREPATH_DEADLINE:-240} != 0 ]] &&
    command -v python3 >/dev/null; then
  export PREPATH_SUBREAPER=1
  exec python3 -I -c '
import ctypes, os, signal, sys
try:
    if ctypes.CDLL(None, use_errno=True).prctl(36, 1, 0, 0, 0) != 0:  # PR_SET_CHILD_SUBREAPER
        print("pre-path watchdog: prctl subreaper refused (errno %d)" % ctypes.get_errno(), file=sys.stderr)
except Exception as e:
    print("pre-path watchdog: no subreaper (%s)" % e, file=sys.stderr)
for s in ("SIGPIPE", "SIGXFSZ"):  # Python ignores these; bash and its children must not inherit that
    if hasattr(signal, s):
        signal.signal(getattr(signal, s), signal.SIG_DFL)
os.execv(sys.argv[1], ["bash", sys.argv[2]])' "${BASH:-/bin/bash}" "${BASH_SOURCE[0]}"
fi
source "$(dirname "${BASH_SOURCE[0]}")/gh_get.sh"
if [[ -r base/tools/merger_spacing.sh ]]; then
  source base/tools/merger_spacing.sh
elif [[ ${OMA_WRITER_SPACING:-} == 1 ]]; then
  exit 1
else
  writer_api_merge() { gh "$@"; }
fi
T0=$(date +%s); TL=""; tick() { TL="$TL $1=$(( $(date +%s) - T0 ))"; }
trap 'if declare -F prepath_disarm >/dev/null; then prepath_disarm --exit; fi; tick end; echo "Tphases=${TL# }"' EXIT
# Comments and labels go through REST: the GraphQL budget of GITHUB_TOKEN (about 1,000 points an hour for the whole
# repository) is kept for the merge itself.
comment() { gh api "repos/$REPO/issues/$PR/comments" -f body="$1" >/dev/null; }
comment_gate() {  # one rejection comment per 8 seconds for all the merger's slots
  local G=/tmp/oma-comment-gate L N; exec 6> "$G.lock"; flock -w 5 6 || return 1
  L=$(cat "$G" 2>/dev/null || echo 0); N=$(date -u +%s)
  if [ $(( N - L )) -ge "${OMA_COMMENT_EVERY:-8}" ]; then echo "$N" > "$G"; flock -u 6; return 0; fi
  flock -u 6; return 1
}
# The merger (backlog.yml, tools/merger_loop.sh v2) is the only caller now; an older merger still running from before
# tools/merger.v2 existed must not report twice, so it does nothing here.
if [ -e base/tools/merger.v2 ] && [ -z "${MERGER_V2:-}" ]; then exit 0; fi
if [ -e base/tools/merger.v3 ] && [ -z "${MERGER_V3:-}" ]; then exit 0; fi   # the v3 merger has taken over
PR=$(head -c 12 artifact/pr.txt | tr -cd '0-9')
[ -n "$PR" ] || exit 0
# A trusted rejection cannot reach the writer. Earlier publication lets
# unrelated reviews proceed while this worker still verifies and reports it.
release_rejected_turn() {
  local slot=${PWD##*/work_} mode limit expiry extra
  local control="${GITHUB_WORKSPACE:-}/base/.github/merger-early-rejections"
  [[ ${OMA_ORDER_MODE:-} == use && -n ${OMA_ORDER_TICKET:-} && -n ${GITHUB_WORKSPACE:-} &&
     $slot =~ ^[1-9][0-9]*$ && -r $control ]] || return 1
  read -r mode limit expiry extra < "$control" || return 1
  [[ $mode == use && -z $extra && $limit =~ ^[1-9][0-9]?$ && $expiry =~ ^[1-9][0-9]{9}$ ]] &&
    (( slot <= limit && ${EPOCHSECONDS:-$(date -u +%s)} < expiry )) || return 1
  jq -se 'length == 1 and .[0].verdict == "rejected"' artifact/verdict.json >/dev/null 2>&1 || return 1
  printf 'none\n' > "$OMA_ORDER_TICKET.path.tmp" && mv -- "$OMA_ORDER_TICKET.path.tmp" "$OMA_ORDER_TICKET.path"
}
if release_rejected_turn; then tick nonwriter; fi
# Pre-path deadline. Every later review waits for this one until it publishes its filing-order path
# (tools/merger_turn.py). On 11 Dec (10:15-10:35Z) one review hung in its reads after prquery for the whole 1200 s worker
# timeout while 78 later reviews gave up after 300 s each; merges stopped for 20 minutes. A watchdog now gives the turn
# up once MERGER_PREPATH_DEADLINE seconds (default 240; 0 = off) pass with no path: it stops this worker's reads and the
# worker exits 75, retried later like any worker that failed before a decision (its own backoff counts it).
# Armed only where later reviews really wait (order mode use or settle).
# Who wins is decided once, by mkdir of $PREPATH_TOKEN: the watchdog takes it before it stops anything, the worker takes
# it (prepath_disarm) before it publishes any path. So a path is never published by a worker the watchdog is stopping,
# and nothing after a publish (a comment, lint, a merge) is ever stopped by the watchdog. A worker that loses the race
# waits for the watchdog to finish, then exits 75 without publishing.
PREPATH_WATCH="" PREPATH_TOKEN="" PREPATH_ERR=""
prepath_procs() {  # $1 the watchdog, $2 the worker, more roots: "pid pgid" of every live descendant of the roots (and
  # each recorded root itself, the worker excepted) outside the watchdog's subtree. Recorded roots keep a read reachable
  # after the worker is gone.
  local spare=$1; shift
  ps -e -o pid=,ppid=,pgid= 2>/dev/null | awk -v roots="$*" -v spare="$spare" '
    BEGIN { n = split(roots, r, " "); worker = r[1]; for (i = 1; i <= n; i++) keep[r[i]] = 1; skip[spare] = 1 }
    { pid[NR] = $1; parent[NR] = $2; group[NR] = $3 }
    END {
      do { added = 0
        for (i = 1; i <= NR; i++) if (!(pid[i] in keep) && !(pid[i] in skip)) {
          if (parent[i] in skip) { skip[pid[i]] = 1; added = 1 }
          else if (parent[i] in keep) { keep[pid[i]] = 1; added = 1 }
        }
      } while (added)
      for (i = 1; i <= NR; i++) if ((pid[i] in keep) && !(pid[i] in skip) && pid[i] != worker) print pid[i], group[i]
    }'
}
prepath_freeze() {  # in prepath_stop: STOP every descendant of $worker and its process group until a scan finds nobody new
  local p g t new
  # what is recorded already (CONT since, after a TERM it ignored) is stopped again first
  (( ${#procs[@]} == 0 )) || kill -STOP "${!procs[@]}" 2>/dev/null || :
  for g in "${!groups[@]}"; do kill -STOP -- "-$g" 2>/dev/null || :; done
  for (( t = 0; t < 40; t++ )); do
    new=0
    while read -r p g; do
      [[ -n ${procs[$p]:-} ]] && continue
      procs[$p]=1; new=1; kill -STOP "$p" 2>/dev/null || :
      if [[ -n $own && $g =~ ^[1-9][0-9]*$ && $g != 1 && $g != "$own" && -z ${groups[$g]:-} ]]; then
        groups[$g]=1; kill -STOP -- "-$g" 2>/dev/null || :
      fi
    done < <(prepath_procs "$me" "$worker" "${!procs[@]}")
    (( new )) || break
    sleep 0.05
  done
}
prepath_kill_all() {  # KILL every recorded process and group still alive (KILL also ends a stopped process)
  local p g
  for p in "${!procs[@]}"; do kill -0 "$p" 2>/dev/null && { kill -KILL "$p" 2>/dev/null || :; }; done
  for g in "${!groups[@]}"; do kill -0 -- "-$g" 2>/dev/null && { kill -KILL -- "-$g" 2>/dev/null || :; }; done
  return 0
}
prepath_stop() {  # in the watchdog: $1 worker. Freeze every read, TERM it and its process group, then KILL what is left
  local worker=$1 me=$BASHPID own="" p g t alive
  local -A procs=() groups=()
  set +e   # a failed signal or a reaped sleep must not end the stop half way
  # Whatever ends the watchdog during the stop (the merger's own timeout sends TERM to the worker's group) must not
  # leave a read stopped: KILL everything recorded first.
  trap 'trap "" TERM INT HUP; prepath_freeze; prepath_kill_all; exit 0' TERM INT HUP
  own=$(ps -o pgid= -p "$worker" 2>/dev/null | tr -d ' ') || own=""
  [[ $own =~ ^[1-9][0-9]*$ ]] || own=""
  # Freeze first: a stopped process cannot start another, so a read a launcher starts during the stop is seen (its
  # parent is still alive and stopped, or it was reparented to the worker, a subreaper). Process groups (timeout makes
  # its own) are frozen whole.
  prepath_freeze
  # TERM while frozen, then let them run to act on it (git removes its lock files on TERM)
  (( ${#procs[@]} == 0 )) || kill -TERM "${!procs[@]}" 2>/dev/null || :
  for g in "${!groups[@]}"; do kill -TERM -- "-$g" 2>/dev/null || :; done
  (( ${#procs[@]} == 0 )) || kill -CONT "${!procs[@]}" 2>/dev/null || :
  for g in "${!groups[@]}"; do kill -CONT -- "-$g" 2>/dev/null || :; done
  for (( t = 0; t < 15; t++ )); do  # 3 s grace
    alive=0
    for p in "${!procs[@]}"; do kill -0 "$p" 2>/dev/null && { alive=1; break; }; done
    (( alive )) || for g in "${!groups[@]}"; do kill -0 -- "-$g" 2>/dev/null && { alive=1; break; }; done
    (( alive )) || break
    sleep 0.2
  done
  # What is left ignored TERM and may have started more since: freeze again (orphans came back to the subreaper
  # worker), then KILL all of it while nothing can run.
  prepath_freeze
  prepath_kill_all
  trap - TERM INT HUP
}
prepath_gave_up() {  # in the worker, once the watchdog has the token: wait for its cleanup, then leave without a path
  trap '' USR1
  if [[ -n $PREPATH_WATCH ]]; then wait "$PREPATH_WATCH" 2>/dev/null || :; fi
  PREPATH_WATCH=""
  echo "filing order: no path published within ${PREPATH_LIMIT}s, gave up the turn; retried later" >&"${PREPATH_ERR:-2}"
  tick prepathstop
  exit 75
}
prepath_disarm() {  # before any path is published, and at exit: take the token, or learn the watchdog has it
  [[ -n $PREPATH_TOKEN ]] || return 0
  trap '' USR1
  if mkdir -- "$PREPATH_TOKEN" 2>/dev/null; then
    if [[ -n $PREPATH_WATCH ]]; then kill "$PREPATH_WATCH" 2>/dev/null || :; wait "$PREPATH_WATCH" 2>/dev/null || :; fi
    PREPATH_WATCH=""
  elif [[ ! -d $PREPATH_TOKEN ]]; then  # mkdir failed for another reason (a full disk): stop the watchdog all the same
    if [[ -n $PREPATH_WATCH ]]; then kill "$PREPATH_WATCH" 2>/dev/null || :; wait "$PREPATH_WATCH" 2>/dev/null || :; fi
    PREPATH_WATCH=""
  elif [[ ${1:-} != --exit ]]; then
    prepath_gave_up
  else
    if [[ -n $PREPATH_WATCH ]]; then wait "$PREPATH_WATCH" 2>/dev/null || :; fi
    PREPATH_WATCH=""
  fi
  rmdir -- "$PREPATH_TOKEN" 2>/dev/null || :
  PREPATH_TOKEN=""
  if [[ -n $PREPATH_ERR ]]; then exec {PREPATH_ERR}>&- || :; fi
  PREPATH_ERR=""
  trap - USR1   # the watchdog is gone: later children must not inherit an ignored USR1
}
prepath_watchdog() {
  local limit=${MERGER_PREPATH_DEADLINE:-240} worker=$$
  [[ $limit =~ ^[0-9]{1,4}$ ]] && limit=$(( 10#$limit )) || limit=240
  (( limit <= 900 )) || limit=900   # well inside the merger's 1200 s worker timeout, so the stop ends before it
  (( limit > 0 )) && [[ ${OMA_ORDER_MODE:-} =~ ^(use|settle)$ && -n ${OMA_ORDER_TICKET:-} ]] || return 0
  [[ -e $OMA_ORDER_TICKET.path ]] && return 0
  PREPATH_LIMIT=$limit PREPATH_TOKEN="$PWD/.prepath-token.$$"
  rmdir -- "$PREPATH_TOKEN" 2>/dev/null || :
  # The give-up line goes to the worker's own stderr (the log), not to a read's redirection (read_pr 2> pr.err).
  exec {PREPATH_ERR}>&2 || { PREPATH_TOKEN=""; return 0; }
  # USR1, not TERM: the merger's own `timeout 1200` (no -k) must still end this worker with TERM's default action.
  # bash runs the trap once the read it is blocked in ends, which the watchdog makes happen.
  trap prepath_gave_up USR1
  (
    trap - EXIT USR1
    exec {PREPATH_ERR}>&-
    end=$(( SECONDS + limit ))
    while (( SECONDS < end )); do
      [[ -e $OMA_ORDER_TICKET.path ]] && exit 0
      kill -0 "$worker" 2>/dev/null || exit 0
      sleep 1
    done
    mkdir -- "$PREPATH_TOKEN" 2>/dev/null || exit 0   # the worker is publishing (or leaving): nothing to stop
    kill -USR1 "$worker" 2>/dev/null || exit 0
    prepath_stop "$worker"
  ) </dev/null >/dev/null 2>&1 &
  PREPATH_WATCH=$!
}
prepath_watchdog
tick pr
read_pr_rest() {
  gh_get "repos/$REPO/pulls/$PR" pr.json '
    type == "object" and
    (.state == "closed" or
     (.state == "open" and (.base.ref | type == "string" and length > 0) and
      (.head.sha | type == "string" and test("^[0-9a-f]{40}$"))))'
}
read_pr() {
  if [[ -n ${GITHUB_WORKSPACE:-} && -r "$GITHUB_WORKSPACE/base/.github/merger-pr-reads" ]]; then
    source base/tools/merger_step_read.sh
    source base/tools/merger_pr_read.sh
    read_current_review_pr read_pr_rest
  else
    read_pr_rest
  fi
}
# A deleted pull request (its author's account removed or flagged: #81694 and #104222-#106105 on 30 Nov) answers
# 404 for good, on pulls/<n> and issues/<n> alike, while its refs/pull/<n>/* stay, so the batch checker keeps its
# verdict and the row came back every 3 minutes, about 500 failed workers an hour. A gone pull request is dropped like a
# closed one: its head is marked done and gets no verdict, so a live one taken for gone would lose its verdict. While
# GitHub is degraded a 404 can be transient for minutes on end (the same read, repeated seconds later, answers 404 again),
# so one burst of 404s is not enough. Gone only on two sightings at least OMA_GONE_AFTER seconds apart (default 10
# minutes; the first is noted in $OMA_GONE_DIR/<n> and the merger does not start a worker for that number until then,
# so the wait costs no pull request reads), and at the second the repository answers and issues/<n> answers 404 too. A sighting
# older than 6 hours starts over. Any other failure (a 502, a timeout, a 404 that does not repeat) still exits 1 and the
# row is retried; a successful read forgets the sighting.
GONE_DIR=${OMA_GONE_DIR:-${GITHUB_WORKSPACE:-$PWD}/gone-prs}
pull_request_gone() {
  local name seen now after=${OMA_GONE_AFTER:-600}
  grep -q 'HTTP 404' pr.err 2>/dev/null || return 1
  [[ $after =~ ^[0-9]{1,6}$ ]] || after=600
  now=${EPOCHSECONDS:-$(date -u +%s)}
  seen=$(head -c 12 "$GONE_DIR/$PR" 2>/dev/null | tr -cd '0-9') || seen=""
  if ! [[ $seen =~ ^[1-9][0-9]{9}$ ]] || (( seen > now || now - seen > 21600 )); then
    mkdir -p "$GONE_DIR" && printf '%s\n' "$now" > "$GONE_DIR/.$PR.tmp" && mv -f -- "$GONE_DIR/.$PR.tmp" "$GONE_DIR/$PR" || true
    echo "pull request #$PR answered 404: first sighting, confirmed again in ${after}s at the earliest" >&2
    return 1
  fi
  if (( now - seen < after )); then
    echo "pull request #$PR answered 404 again $(( now - seen ))s after the first sighting: too soon to confirm" >&2
    return 1
  fi
  name=$(gh api "repos/$REPO" --jq .full_name 2>/dev/null) && [[ ${name,,} == "${REPO,,}" ]] || return 1
  gh api "repos/$REPO/issues/$PR" > /dev/null 2> gone.err && return 1
  grep -q 'HTTP 404' gone.err || return 1
  rm -f -- "$GONE_DIR/$PR"
}
REVIEW_TREE="" REVIEW_PENDING=""
if ! read_pr 2> pr.err; then
  cat pr.err >&2
  if pull_request_gone; then echo "skip: pull request #$PR not found (deleted), nothing to report"; exit 0; fi
  exit 1
fi
rm -f -- "$GONE_DIR/$PR" 2>/dev/null || true
cat pr.err >&2
[ "$(jq -r .state pr.json)" = open ] || exit 0   # merged or closed meanwhile: nothing to report
# Only pull requests into main are ever merged or credited: a pull request into another branch runs whatever copy of
# check-proof that branch holds, which proves nothing.
[ "$(jq -r .base.ref pr.json)" = main ] || { echo "not into main: ignored"; exit 0; }
# A moved head has no decision. Its ordinary run can retire, but a later
# force-push back to this head must remain eligible for trusted review.
current_head=$(jq -er '.head.sha | select(type == "string" and test("^[0-9a-f]{40}$"))' pr.json)
if [[ $current_head != "$HEAD_SHA" ]]; then
  touch stale.flag
  echo "skip: stale (head moved)"
  exit 0
fi
# An infrastructure proposal (title "[infra] ...", any case) is never a submission, whatever files it touches: no
# verdict, comment, label, close or merge from here, ever. Maintainers review and merge those by hand.
# A batch ("[batch] ...", many files) is taken by its own job (tools/batch_pr.sh), never from here either.
# "[site] ..." is the subject of the site batch job's own landings on main (tools/site_batch.sh): a pull request titled
# so is never merged from here, so no commit of this merger can be taken for one of them. Its author is told so, once
# (the marker sitetitle.<pr>, as the waiting comment's), with what to do: rename it and push again; while the comment
# gate is closed the pull request is held (not given a verdict), so the comment is tried again at a later pass.
if jq -e '(.title // "") | test("^[\\s\\p{Cc}]*\\[(infra|batch|site)\\]"; "i")' pr.json >/dev/null; then
  prepath_disarm
  if [[ -n ${OMA_ORDER_TICKET:-} ]]; then
    { printf 'none\n' > "$OMA_ORDER_TICKET.path.tmp" && mv -- "$OMA_ORDER_TICKET.path.tmp" "$OMA_ORDER_TICKET.path"; } || true
  fi
  if jq -e '(.title // "") | test("^[\\s\\p{Cc}]*\\[site\\]"; "i")' pr.json >/dev/null; then
    if source "$(dirname "${BASH_SOURCE[0]}")/site_receipt.sh"; then
      site_receipt_comment_once "$PR" "Not checked: a title starting with \`[site]\` is kept for the site's batch job (its own commits on main), so the merger never merges this pull request. Rename it (for instance after the problem it is for) and push a new commit to have it checked. This is said once." sitetitle
      if MARKS=$(site_yield_marks) && [[ ! -e $MARKS/sitetitle.$PR ]]; then
        # (the comment gate was closed: held, no verdict, so a later pass tries the comment again)
        touch order_hold.flag
        echo "held: title starts with [site], its comment deferred (gate): tried again at a later pass"
        exit 0
      fi
    fi
    echo "skip: title starts with [site] (kept for the site batch job's landings): never merged from here; its author is told once"
    exit 0
  fi
  echo "skip: infrastructure proposal or batch, left for a maintainer or the batch job"
  exit 0
fi
# The changed files and the checked file come from git, which does not use the API budget. The head comes first:
# while .github/batch-head-routes is on main, the one-file rule is read from refs/pull/<n>/head (tools/batch_heads.py:
# one parent that main contains, then exactly one added file not on main, or exactly one modified proofs/<id>.lean
# that main holds as that parent does: the diff GitHub's merge into main would show). Reading refs/pull/<n>/merge
# makes GitHub build and write a test merge (a full tree and a ref, under the repository's write lock), so the merge
# ref is read only when the head cannot prove the answer (two parents, more commits, a parent older than the graph,
# the file already on main or changed there since, more than one path), or when the switch is off; the API is the
# fallback after that, as before. The graph of main's commits (no trees) is shared by the slots.
main_graph() {  # $1: a commit of main. Afterwards the shared commits-only graph of main ($HEAD_GRAPH) holds it.
  local config
  HEAD_GRAPH="${GITHUB_WORKSPACE:-$PWD}/head-graph.git"
  config=$(git -C base rev-parse --path-format=absolute --git-path config) || return 1
  # Every review comes here while the switch is on: when the graph already holds this main (main moves a few times a
  # minute, reviews come several times as often), answer without the lock, so the slots queue only for a real fetch.
  [[ -d $HEAD_GRAPH ]] && git --no-lazy-fetch -C "$HEAD_GRAPH" cat-file -e "$1^{commit}" 2>/dev/null && return 0
  ( flock -w 60 9 || exit 1
    if [[ ! -d $HEAD_GRAPH ]]; then
      git init -q --bare "$HEAD_GRAPH" && git -C "$HEAD_GRAPH" config remote.origin.promisor true &&
        git -C "$HEAD_GRAPH" config remote.origin.partialclonefilter tree:0 || exit 1
    fi
    # --no-lazy-fetch: the graph is a promisor (tree:0) clone, so a plain cat-file -e of a commit it lacks fetches it
    # from GitHub with no time limit, under the lock every slot waits on (11 Dec: one review hung 1200 s here while
    # GitHub throttled). Only the bounded fetch below may go to GitHub.
    git --no-lazy-fetch -C "$HEAD_GRAPH" cat-file -e "$1^{commit}" 2>/dev/null ||
      timeout -k 5 60 git --git-dir="$HEAD_GRAPH" -c include.path="$config" fetch -q --no-tags --filter=tree:0 \
        --depth "${HEAD_GRAPH_DEPTH:-20000}" origin "+$1:refs/graph/main"
  ) 9> "$HEAD_GRAPH.lock"
}
# Per-review fetches (head_files, the merge ref, the lint and landed reads of main below) and the group leader's
# refs (git_merge.sh) write their objects into this slot's repository, and nothing collects them before the slot's
# next refresh: 12 Dec 03:38Z, 48 slots held 11.2 GB of such private packs and 2.6 GB of loose objects (disk_diag),
# the review disk fell ~260 MB/min. So, before this review's first fetch, put the slot back as it was copied: the
# first review after a slot copy records its refs, packs, loose objects and shallow file; each later one resets the
# lint-checkout index paths to HEAD, puts every ref back (deletes new ones, restores moved ones, one transaction),
# drops the reflogs and FETCH_HEAD, restores the shallow file and only then deletes every pack and loose object
# that is not on the record. No reachability walk; every step that fails stops before any object is deleted.
# A refresh (rsync --delete) removes the record, so it is taken again. MERGER_SLOT_CLEAN=0 turns it off.
slot_clean() {
  [[ ${MERGER_SLOT_CLEAN:-1} != 0 ]] || return 0
  local gd rec n=0 kb=0 f name oid ref sym
  gd=$(git -C base rev-parse --absolute-git-dir 2>/dev/null) && [[ -d $gd/objects/pack ]] || return 0
  rec=$gd/oma-slot-objects
  [[ ! -e $gd/gc.pid ]] || return 0   # a repack in progress here may be moving recorded objects into a new pack
  if [[ ! -s $rec/list ]]; then
    # never let git repack this slot behind the record's back (actions/checkout sets 0; the slot copies that config),
    # and keep no reflog that could point at an object this cleanup deletes
    [[ $(git -C base config --get gc.auto 2>/dev/null) == 0 ]] || git -C base config gc.auto 0 || return 0
    [[ $(git -C base config --get maintenance.auto 2>/dev/null) == false ]] || git -C base config maintenance.auto false || return 0
    [[ $(git -C base config --get core.logAllRefUpdates 2>/dev/null) == false ]] || git -C base config core.logAllRefUpdates false || return 0
    rm -rf -- "$rec" && mkdir -p "$rec" || return 0
    if [[ -f $gd/shallow ]]; then cp -p -- "$gd/shallow" "$rec/shallow" || { rm -rf -- "$rec"; return 0; }; fi
    git -C base for-each-ref --format='%(objectname) %(refname) %(symref)' > "$rec/refs" || { rm -rf -- "$rec"; return 0; }
    ( cd "$gd/objects" && { find pack -maxdepth 1 -type f -name 'pack-*'; find . -mindepth 2 -maxdepth 2 -type f -path './[0-9a-f][0-9a-f]/*'; } ) |
      LC_ALL=C sort > "$rec/list.new" && echo end >> "$rec/list.new" && mv -- "$rec/list.new" "$rec/list" || rm -rf -- "$rec"
    return 0
  fi
  [[ $(tail -n 1 "$rec/list") == end && -f $rec/refs ]] || { rm -rf -- "$rec"; return 0; }   # a cut record: take it again
  # A git that outlived the previous review here (an inner timeout's fetch or push survives the worker's outer
  # timeout: each GNU timeout is its own process group) may still be writing refs or reading objects: leave the
  # slot alone this time. Busy = a live process, other than this review's own
  # (its launcher above, its watchdog and children below), that works in the slot, names its .git or this slot's
  # work_N/base, or has its .git in GIT_DIR/alternates. One scan of /proc; no /proc or a failed scan skips.
  local busy
  busy=$(python3 -I - "${gd%/.git}" "$gd" "$$" 2>/dev/null <<'PY'
import os, re, sys
top, gd, me = sys.argv[1], sys.argv[2], int(sys.argv[3])
m = re.search(r"/base_([0-9]+)$", top)
work = os.path.join(os.path.dirname(top), "work_" + m.group(1), "base") if m else None
ppid = {}
for d in os.listdir("/proc"):
    if d.isdigit():
        try:
            st = open("/proc/%s/stat" % d).read()
            ppid[int(d)] = int(st[st.rindex(")") + 2:].split()[1])
        except (OSError, ValueError):
            pass
if not ppid:
    print("no /proc"); sys.exit(0)
own, p = set(), me
while p > 1 and p not in own:          # this review's launcher chain
    own.add(p); p = ppid.get(p, 0)
def mine(p):                           # this review's watchdog, its children, this scan
    seen = set()
    while p > 1 and p not in seen:
        if p == me: return True
        seen.add(p); p = ppid.get(p, 0)
    return False
needles = [gd + "/", gd + "\0", top + "\0"] + ([work] if work else [])
for p in ppid:
    if p in own or p == os.getpid() or mine(p):
        continue
    try:
        cwd = os.readlink("/proc/%d/cwd" % p)
    except OSError:
        continue                       # not ours to read: another user's process
    if cwd == top or cwd.startswith(top + "/"):
        print("pid %d works in the slot" % p); sys.exit(0)
    for f in ("cmdline", "environ"):
        try:
            b = open("/proc/%d/%s" % (p, f), "rb").read().decode("utf-8", "replace") + "\0"
        except OSError:
            continue
        if any(n in b for n in needles):
            print("pid %d names the slot" % p); sys.exit(0)
PY
  ) || busy="scan failed"
  if [[ -n $busy ]]; then echo "slot clean: skipped ($busy)"; return 0; fi
  # Nobody else is in the slot, so every lock and temporary object file left in it is a leftover of a killed git
  # (head_files' 30 s fetch timeout kills about half of them: 12 Dec 07:30-07:50Z, 47 of 48 cleanups skipped on
  # such files when they still counted as "busy"). Remove them first: a ref lock would fail the ref transaction.
  local stale=0 stale_names="" age
  while IFS= read -r -d '' f; do
    if (( stale < 3 )); then   # name the first few (path in .git, age), so the vlog shows what killed gits leave
      age=$(( $(date +%s) - $(stat -c %Y "$f" 2>/dev/null || date +%s) ))
      stale_names+=" ${f#"$gd"/}:${age}s"
    fi
    kb=$(( kb + $(stat -c %b "$f" 2>/dev/null || echo 0) / 2 )); rm -f -- "$f" && stale=$((stale + 1))
  done < <(
    find "$gd" -maxdepth 4 -type f \( -name '*.lock' -o -name 'tmp_pack_*' -o -name 'tmp_idx_*' -o -name 'tmp_rev_*' \
      -o -name 'tmp_obj_*' -o -name 'tmp_bitmap_*' -o -name 'tmp_mtimes_*' \) ! -path "$rec/*" -print0 2>/dev/null)
  git -C base reset -q -- statements reductions data content/proposals 2>/dev/null || return 0
  # refs: every ref that is not on the record goes, every recorded one gets its recorded value (symbolic refs are left)
  awk 'NF == 2 {print $2}' "$rec/refs" > "$rec/refnames" &&
    git -C base for-each-ref --format='%(objectname) %(refname) %(symref)' > "$rec/refs.now" || return 0
  {
    while read -r oid ref sym; do
      [[ -z $sym ]] || continue
      grep -qxF -- "$ref" "$rec/refnames" || printf 'delete %s\n' "$ref"
    done < "$rec/refs.now"
    while read -r oid ref sym; do
      [[ -z $sym ]] || continue
      [[ $(git -C base rev-parse -q --verify "$ref" 2>/dev/null) == "$oid" ]] || printf 'update %s %s\n' "$ref" "$oid"
    done < "$rec/refs"
  } > "$rec/refs.todo" || return 0
  if [[ -s $rec/refs.todo ]]; then git -C base update-ref --stdin < "$rec/refs.todo" || return 0; fi
  rm -f -- "$gd/FETCH_HEAD" && rm -rf -- "$gd/logs/refs/oma" "$gd/logs/refs/remotes" || return 0
  # shallow: replaced whole (a truncated shallow file reads as "not shallow": walks from HEAD then fail)
  if [[ -f $rec/shallow ]]; then
    cp -p -- "$rec/shallow" "$gd/shallow.oma-tmp" && mv -f -- "$gd/shallow.oma-tmp" "$gd/shallow" ||
      { rm -f -- "$gd/shallow.oma-tmp"; return 0; }
  else
    rm -f -- "$gd/shallow" || return 0
  fi
  while IFS= read -r f; do
    name=${f##*/}
    # packs: whole pack-<hash>.* sets only (never a tmp_pack_* or tmp_idx_* that some other git may be writing)
    [[ $f == pack/pack-* || $f =~ ^\./[0-9a-f]{2}/[0-9a-f]{38,62}$ ]] || continue
    [[ $f == pack/* && ! $name =~ ^pack-[0-9a-f]{40,64}\.(pack|idx|rev|bitmap|keep|promisor|mtimes)$ ]] && continue
    kb=$(( kb + $(stat -c %b "$gd/objects/$f" 2>/dev/null || echo 0) / 2 ))
    rm -f -- "$gd/objects/$f" && n=$((n + 1))
  done < <( cd "$gd/objects" && { find pack -maxdepth 1 -type f -name 'pack-*'; find . -mindepth 2 -maxdepth 2 -type f -path './[0-9a-f][0-9a-f]/*'; } |
            LC_ALL=C sort | LC_ALL=C comm -23 - <(sed '$d' "$rec/list") )
  (( n == 0 && stale == 0 )) || echo "slot clean: $n files, $(( kb / 1024 )) MB, $stale leftover lock/tmp${stale_names:+ (}${stale_names# }${stale_names:+)}"
}
head_files() {
  local main
  [[ -r ${GITHUB_WORKSPACE:-}/base/.github/batch-head-routes ]] || return 1
  # Bounded, so a slow GitHub sends the review on to the merge ref instead of holding the slot.
  if ! timeout -k 5 30 git -C base fetch -q --atomic --no-tags --no-write-fetch-head --refmap= --depth 2 origin \
      "+refs/pull/$PR/head:refs/oma/review/head" "+refs/heads/main:refs/oma/review/main" 2>/dev/null; then
    HEAD_FETCH_FAILED=1
    if declare -F tick >/dev/null; then tick headfetchfail; fi
    return 1
  fi
  if declare -F tick >/dev/null; then tick headfetched; fi
  [[ $(git -C base rev-parse --verify refs/oma/review/head) == "$HEAD_SHA" ]] &&
    main=$(git -C base rev-parse --verify refs/oma/review/main) || return 1
  if ! main_graph "$main"; then
    if declare -F tick >/dev/null; then tick graphfail; fi
    return 1
  fi
  if declare -F tick >/dev/null; then tick graphready; fi
  GIT_NO_LAZY_FETCH=1 python3 -I base/tools/batch_heads.py files base "$HEAD_GRAPH" "$main" "$PR" "$HEAD_SHA" > head-files.json || return 1
  mv head-files.json files.json && echo "$main" > mergebase.txt
}
slot_clean || :
# Only after transport failure. A successful fetch with a moved head, a
# conflicting diff or an incomplete ancestry keeps the normal merge route.
projected_addition() {
  local ROOT=${GITHUB_WORKSPACE:-} tree=${REVIEW_TREE:-} staged=0
  [[ $HEAD_FETCH_FAILED == 1 && -n $ROOT && ${PWD##*/work_} =~ ^([1-9]|1[0-6])$ &&
     ( -n $tree || -n ${REVIEW_PENDING:-} ) ]] &&
    [[ $(step_read_mode "${PWD##*/work_}" merger-pr-reads) == use ]] || return 1
  if [[ -z $tree ]]; then
    tree=$(read_unhinted_addition) || return 1
    staged=1
  fi
  python3 -I base/tools/review_patch.py --projection "$REPO" "$PR" "$HEAD_SHA" \
    <<< "$tree" > projected-files.json || return 1
  mv -- projected-files.json files.json || return 1
  REVIEW_TREE=$tree
  if (( staged )); then tick pathverified; fi
  return 0
}
GITREF=0 REST_FILES=0 HEAD_FETCH_FAILED=0 PROJECTED_FILES=0
if head_files; then
  tick headref; GITREF=1
elif projected_addition; then
  tick projectedfiles; PROJECTED_FILES=1
elif [[ -n ${GITHUB_WORKSPACE:-} && -r "$GITHUB_WORKSPACE/base/.github/merger-rejected-diff" ]] &&
    PR="$PR" bash base/tools/rejected_diff.sh > files.json; then
  tick filteredrefs
# Bounded like every other read before the filing-order path is published: while this fetch hangs (GitHub read
# failures, 9 Dec), every later review waits for this one (tools/merger_turn.py).
elif timeout -k 5 "${MERGE_REF_FETCH_TIMEOUT:-60}" git -C base fetch -q --no-tags --depth 2 origin "refs/pull/$PR/merge" 2>/dev/null \
   && [ "$(git -C base rev-parse FETCH_HEAD^2 2>/dev/null)" = "$HEAD_SHA" ]; then
  git -C base diff --name-status FETCH_HEAD^1 FETCH_HEAD > names.txt
  python3 -I -c '
import json
st = {"A": "added", "M": "modified", "D": "removed"}
rows = [l.rstrip("\n").split("\t") for l in open("names.txt") if l.strip()]
json.dump([{"filename": r[-1], "status": st.get(r[0][0], r[0])} for r in rows], open("files.json", "w"))'
  git -C base rev-parse FETCH_HEAD^1 > mergebase.txt   # main as GitHub merged it (parent shas kept: later fetches move FETCH_HEAD)
  GITREF=1
else
  REST_FILES=1
  gh_get "repos/$REPO/pulls/$PR/files" files.json '
    type == "array" and all(.[]; type == "object" and
    (.filename | type == "string") and (.status | type == "string"))'
fi
tick refs; python3 -I - <<'PY' > decision.txt
import json, re
files = json.load(open("files.json")); v = json.load(open("artifact/verdict.json"))
cat = {p["id"]: p for p in json.load(open("base/data/catalog.json"))["problems"]}
verdict, reason = v.get("verdict", "fault"), v.get("reason", "")
st = files[0]["status"] if len(files) == 1 else ""
m = re.fullmatch(r"(proofs|reductions|statements)/([A-Za-z0-9_.'\-]+)\.lean", files[0]["filename"]) if st == "added" or (st == "modified" and files[0]["filename"].startswith("proofs/")) else None
path = files[0]["filename"] if m else ""
pid = m.group(2) if m else None
if not m or v.get("problem") not in (None, pid):
    verdict, reason = "rejected", "a pull request must add exactly one file proofs/<id>.lean, reductions/<id>.R<n>.lean or statements/<id>.lean"
print(verdict); print(path); print(v.get("kind", "")); print(v.get("polarity", "proof")); print(reason.replace("\n", " ")[:900]); print("replace" if st == "modified" else "new")
PY
mapfile -t D < decision.txt
VERDICT="${D[0]}"; FPATH="${D[1]}"; KIND="${D[2]}"; POL="${D[3]}"; REASON="${D[4]}"; MODE="${D[5]:-new}"
PID="$(basename "$FPATH" .lean)"
publish_order_path() {
  prepath_disarm
  [[ -n ${OMA_ORDER_TICKET:-} && ${OMA_ORDER_MODE:-off} != off ]] || return 0
  if ! { printf '%s\n' "$1" > "$OMA_ORDER_TICKET.path.tmp" && mv "$OMA_ORDER_TICKET.path.tmp" "$OMA_ORDER_TICKET.path"; }; then
    [[ "$OMA_ORDER_MODE" = observe ]] || return 1
    tick orderunavailable
  fi
}
# The trusted head and one-file diff already fixed the only possible write.
# An older review can still be held or rejected by the checks below.
if [[ $VERDICT == accepted ]]; then publish_order_path "$FPATH"; fi
# A flagged statement (content/open_review.json "flagged" on main: mis-stated, vacuous or trivial) is not proved for
# points: a proof of its id while main has none yet gets no verdict, comment, label, close or merge, exactly like a
# number in tools/merger_hold.txt. The run is not marked done (order_hold.flag), so it gets its verdict, in its place,
# once the flag is resolved. The id is the checked file's (git diff of the head or the merge ref, above), never the
# artifact's; the review files are read from main (tools/flagged_hold.sh), never from the pull request. Statements,
# reductions and shorter replacements of a proof on main are not affected.
if [[ $FPATH =~ ^proofs/ && $MODE == new ]] && source "$(dirname "${BASH_SOURCE[0]}")/flagged_hold.sh" &&
   FLAG_HELD=$(flagged_hold "$PID" ${GITHUB_WORKSPACE:+"$GITHUB_WORKSPACE/base"} base); then
  prepath_disarm
  if [[ -n ${OMA_ORDER_TICKET:-} ]]; then
    { printf 'none\n' > "$OMA_ORDER_TICKET.path.tmp" && mv -- "$OMA_ORDER_TICKET.path.tmp" "$OMA_ORDER_TICKET.path"; } || true
  fi
  touch order_hold.flag
  echo "$FLAG_HELD"
  exit 0
fi
# Filed early (owner's rule, 30 Nov, #146024): a proof opened before its statement or reduction was on main is
# rejected for good and closed, keyed on the pull request (label filed-early), so a later push or a reopening cannot
# revive it and win the race against those who waited for the prerequisite as join.txt asks. A proof whose
# prerequisite was on main when it was filed is not affected.
PREFILED_LABEL=filed-early PREFILED=0 PREREQ=""
# Reopened by the owner after a wrongful filed-early close (tools/reopen_filed_early.py, 12 Dec): a pull request with
# this label is judged as if it had been opened at FILED_EARLY_REOPEN_AT (its reopening), and never as grandfathered:
# its leftover filed-early label is not final, and its own proof (whose prerequisite was on main by then) passes. The
# exemption is not a free pass for its head: the author can push any other file to it, and a proof of a problem whose
# statement or reduction reaches main after FILED_EARLY_REOPEN_AT is filed early as usual (else a reopened pull
# request, oldest first in the merger's queue, could be pre-filed for every future statement). Only a maintainer (or
# the reopen workflow's token) can set a label, so a contributor cannot exempt their own pull request.
PREFILED_EXEMPT_LABEL=filed-early-reopened
FILED_EARLY_REOPEN_AT=${OMA_FILED_EARLY_REOPEN_AT:-2026-12-12T13:30:00Z}
[[ $FILED_EARLY_REOPEN_AT =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9:]{8}Z$ ]] || FILED_EARLY_REOPEN_AT=2026-12-12T13:30:00Z
filed_early_exempt() {
  jq -e --arg l "$PREFILED_EXEMPT_LABEL" '(.labels // []) | map(.name) | index($l) != null' pr.json >/dev/null 2>&1
}
# Grace (seconds): a proof opened less than this long before its prerequisite reached main is not filed early. The
# moment a file reaches main is the merger's push, which GitHub's merged_at trails by seconds to minutes; the
# grace also absorbs the clock of the runner that made the merge commit.
FILED_EARLY_GRACE=${OMA_FILED_EARLY_GRACE:-300}
[[ $FILED_EARLY_GRACE =~ ^[0-9]{1,6}$ ]] || FILED_EARLY_GRACE=300
# The merge commit's committer time may move the arrival at most this many seconds before merged_at (12 Dec audit:
# the lag was 20 s to 16 min). A committer date is whatever the commit says: a commit not made by the merger (a
# fast-forward, a commit built long before its push) cannot backdate a prerequisite by more than this.
FILED_EARLY_MAX_LAG=${OMA_FILED_EARLY_MAX_LAG:-1800}
[[ $FILED_EARLY_MAX_LAG =~ ^[0-9]{1,6}$ ]] || FILED_EARLY_MAX_LAG=1800
# Grandfathering (owner, 1 Dec, #164493): a pull request opened before the rule existed (commit 9f67fe6b5, 30 Nov
# 09:35:32 UTC) is judged under the old rule: once its prerequisite is on main it is checked and merged normally.
# Pull requests already labelled filed-early stay closed.
FILED_EARLY_RULE_AT=${OMA_FILED_EARLY_RULE_AT:-2026-11-30T09:35:32Z}  # tests move the cutoff
grandfathered() {
  local created
  ! filed_early_exempt || return 1   # reopened: judged as opened at its reopening (FILED_EARLY_REOPEN_AT)
  created=$(jq -r '.created_at // empty' pr.json)
  [[ $created =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9:]{8}Z$ && $created < $FILED_EARLY_RULE_AT ]]
}
prerequisite_of() {  # the file a proof of $PID waits for: its step's reduction, or its statement
  if [[ $PID =~ ^(.+\.R[0-9]{1,2})\.H[1-4]$ ]]; then echo "reductions/${BASH_REMATCH[1]}.lean"; else echo "statements/$PID.lean"; fi
}
# When the prerequisite reached main: the earlier of the merged_at of the pull request that brought its first commit
# (REST commits/<sha>/pulls) and the committer time of that pull request's merge commit on main (its
# merge_commit_sha: the merger's own two-parent commit, dated by the merger's runner when it made it, before it pushed
# it). The merger lands pull requests by git push (tools/git_merge.sh); GitHub sets merged_at only when it has
# processed that push, 20 s to 16 min later (12 Dec audit: 430 proofs opened in that window, with the statement
# already on main, were closed for good as filed early; e.g. statements/mo-224887.lean on main 02:58:11, proof
# #262496 opened 02:58:43, merged_at 02:58:49). The committer time is the one main_sync.py and the site's filed-early
# check use. The contributor's commit date is still never used: it is the contributor's clock, hours before the merge
# (statements/mo-156106.lean: 29 Nov 21:25, merged 30 Nov 08:58). No API here reads base: the slots share it, and its
# FETCH_HEAD can be another slot's fetch (two good PRs were closed that way on 30 Nov).
# Prints "absent", or "at <ISO time>"; fails on any doubt (an error, an odd answer, no merged pull request).
# Resolve the oldest commit from live main on each call. The merged time tied
# to that exact commit can be reused across worker slots on the same runner.
prerequisite_reached() {
  local first n at history cache_dir cache_key="" cache_file="" c_repo c_prereq c_first cached tmp
  history=$(timeout 20 gh api "repos/$REPO/commits?sha=main&path=$PREREQ&per_page=100" \
    --jq 'if type == "array" then "\(length) \(if length > 0 then last.sha else "-" end)" else empty end' 2>/dev/null) || return 1
  [[ $history != *$'\n'* ]] || return 1
  read -r n first <<< "$history"
  [[ $n =~ ^(0|[1-9][0-9]?)$ ]] || return 1  # a full page cannot establish the oldest commit
  if (( n == 0 )); then [[ $first == - ]] || return 1; echo absent; return 0; fi
  [[ $first =~ ^[0-9a-f]{40}$ ]] || return 1

  cache_dir="${OMA_PREREQ_CACHE:-${GITHUB_WORKSPACE:+${RUNNER_TEMP:+$RUNNER_TEMP/oma-prereq-merged}}}"
  if [[ -n "$cache_dir" ]]; then
    if command -v sha256sum >/dev/null 2>&1; then
      read -r cache_key _ < <(printf '%s\0%s' "$REPO" "$PREREQ" | sha256sum) || cache_key=""
    elif command -v shasum >/dev/null 2>&1; then
      read -r cache_key _ < <(printf '%s\0%s' "$REPO" "$PREREQ" | shasum -a 256) || cache_key=""
    fi
    if [[ $cache_key =~ ^[0-9a-f]{64}$ ]]; then
      cache_file="$cache_dir/$cache_key"
      if [[ -r "$cache_file" ]] && IFS=$'\t' read -r c_repo c_prereq c_first cached < "$cache_file" 2>/dev/null; then
        if [[ "$c_repo" == "$REPO" && "$c_prereq" == "$PREREQ" && "$c_first" == "$first" &&
              $cached =~ ^at2\ [0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$ ]]; then
          echo "at ${cached#at2 }"   # at2: dated by the merge commit too (an "at" line is merged_at alone: ignored)
          return 0
        fi
      fi
    fi
  fi
  # Every pull request built on that commit is listed (proofs of its steps too): only the one titled with the
  # prerequisite's id is the one that brought it.
  local brought merge_sha committed
  brought=$(timeout 20 gh api "repos/$REPO/commits/$first/pulls?per_page=100" 2>/dev/null |
    jq -r --arg id "$(basename "$PREREQ" .lean)" '[.[] | select(.merged_at != null and .base.ref == "main" and
      ((.title // "") | gsub("^\\s+|\\s+$"; "")) == $id)] | sort_by(.merged_at) | first // empty |
      "\(.merged_at) \(.merge_commit_sha // "-")"' 2>/dev/null) || return 1
  read -r at merge_sha <<< "$brought"
  [[ $at =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$ ]] || return 1
  # merged_at trails the push: the merge commit's committer time is when the file was put on main. No merge commit,
  # or an unreadable one, is a doubt (never merged_at alone: that is the lag that closed good pull requests).
  [[ $merge_sha =~ ^[0-9a-f]{40}$ ]] || return 1
  committed=$(timeout 20 gh api "repos/$REPO/commits/$merge_sha" --jq '.commit.committer.date // empty' 2>/dev/null) || return 1
  [[ $committed =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9:]{8}(Z|[+-][0-9]{2}:[0-9]{2})$ ]] || return 1
  committed=$(date -u -d "$committed" +%Y-%m-%dT%H:%M:%SZ 2>/dev/null) || return 1
  [[ $committed =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$ ]] || return 1
  if [[ $committed < $at ]]; then
    local at_s c_s
    at_s=$(date -u -d "$at" +%s 2>/dev/null) && c_s=$(date -u -d "$committed" +%s 2>/dev/null) || return 1
    (( c_s >= at_s - FILED_EARLY_MAX_LAG )) || c_s=$(( at_s - FILED_EARLY_MAX_LAG ))
    at=$(date -u -d "@$c_s" +%Y-%m-%dT%H:%M:%SZ 2>/dev/null) || return 1
  fi
  if [[ -n "$cache_file" ]] && mkdir -p "$cache_dir" 2>/dev/null &&
     tmp=$(mktemp "$cache_file.tmp.XXXXXX" 2>/dev/null); then
    if ! printf '%s\t%s\t%s\tat2 %s\n' "$REPO" "$PREREQ" "$first" "$at" 2>/dev/null > "$tmp" ||
       ! mv -f "$tmp" "$cache_file" 2>/dev/null; then
      rm -f "$tmp" 2>/dev/null || true
    fi
  fi
  echo "at $at"
}
filed_before_prerequisite() {  # $1 = rejected (a missing prerequisite counts) or accepted (it must have been merged)
  local created r
  [[ $FPATH =~ ^proofs/ ]] || return 1
  PREREQ=$(prerequisite_of)
  created=$(jq -r '.created_at // empty' pr.json)
  [[ $created =~ ^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9:]{8}Z$ ]] || return 1
  if filed_early_exempt && [[ $created < $FILED_EARLY_REOPEN_AT ]]; then created=$FILED_EARLY_REOPEN_AT; fi
  r=$(prerequisite_reached) || return 1
  # absent: a proof of a catalogue problem has no statements/ file at all; only a missing-prerequisite rejection means it
  if [[ $r == absent ]]; then [[ $1 == rejected ]]; return; fi
  # filed early only when opened more than the grace before the prerequisite reached main (any unreadable time: no)
  local opened reached
  opened=$(date -u -d "$created" +%s 2>/dev/null) && reached=$(date -u -d "${r#at }" +%s 2>/dev/null) || return 1
  [[ $opened =~ ^[0-9]+$ && $reached =~ ^[0-9]+$ ]] || return 1
  (( opened + FILED_EARLY_GRACE < reached ))
}
if filed_early_exempt; then
  echo "labelled $PREFILED_EXEMPT_LABEL (reopened): judged as opened at $FILED_EARLY_REOPEN_AT"
fi
if ! filed_early_exempt &&
   jq -e --arg l "$PREFILED_LABEL" '(.labels // []) | map(.name) | index($l) != null' pr.json >/dev/null 2>&1; then
  PREFILED=1; [[ $FPATH =~ ^proofs/ ]] && PREREQ=$(prerequisite_of)
elif [[ $VERDICT == rejected ]] &&
     [[ $REASON == *"has no Lean statement yet: send statements/"* || $REASON == *"a step needs its reduction merged first: wait for reductions/"* ]] &&
     ! grandfathered && filed_before_prerequisite rejected; then
  PREFILED=1
fi
if [[ $PREFILED == 1 ]]; then
  VERDICT=rejected
  REASON="filed before its ${PREREQ:+prerequisite \`$PREREQ\` }statement/reduction was merged; open a new pull request once it is on main"
fi
if [[ $VERDICT != accepted ]]; then publish_order_path none; fi
prepath_disarm   # every path is published by now (or the order is off): nothing later can hold the turn
# The merger runs this script from work_<slot>. Its shared base is refreshed from main;
# changing the rollout limit there takes effect without restarting the dispatcher.
trusted_lint() {
  local output="${RELINT:-/tmp/relint.json}" mode="" limit="" slot="${PWD##*/work_}"
  local control="${GITHUB_WORKSPACE:-}/base/.github/merger-lint-catalog"
  local rc=0 trial_rc=0
  if [[ -n "${GITHUB_WORKSPACE:-}" && -n "${RUNNER_TEMP:-}" && "$slot" =~ ^[1-9][0-9]*$ && -r "$control" ]]; then
    read -r mode limit < "$control" || mode=""
  fi
  if ! [[ "$limit" =~ ^[1-9][0-9]*$ ]] || (( slot > limit )); then mode=""; fi
  if [ "$mode" = use ]; then
    (cd base && python3 -I tools/lint.py "$FPATH" data/catalog.json --id-cache "$RUNNER_TEMP/oma-lint-ids") > "$output" || rc=$?
    if jq -e --argjson rc "$rc" '(.ok == true and $rc == 0) or (.ok == false and $rc == 1)' "$output" >/dev/null; then
      tick indexed; return "$rc"
    fi
    tick indexfallback; rc=0
  fi
  (cd base && python3 -I tools/lint.py "$FPATH" data/catalog.json) > "$output" || rc=$?
  if [ "$mode" = shadow ]; then
    (cd base && python3 -I tools/lint.py "$FPATH" data/catalog.json --id-cache "$RUNNER_TEMP/oma-lint-ids") > trial-lint.json || trial_rc=$?
    if [ "$rc" = "$trial_rc" ] && [ -s "$output" ] && cmp -s "$output" trial-lint.json; then
      tick indexmatch
    else
      tick indexmismatch
    fi
  fi
  return "$rc"
}
# Defence in depth: re-run the linter from main (trusted code) on the exact file at the checked commit.
# Its verdict on kind and polarity replaces whatever the untrusted artifact claimed.
tick decide
writer_admission_mode() {
  local control="${GITHUB_WORKSPACE:-}/base/.github/merger-dedicated-writer" mode slots expiry width extra grant now
  local slot=${PWD##*/work_}
  [[ -n ${OMA_ORDER_TICKET:-} && -n ${OMA_ORDER_ROW:-} && -n ${GITHUB_WORKSPACE:-} &&
     ${OMA_ORDER_MODE:-off} == use && $slot =~ ^[1-9][0-9]*$ && -r $control ]] || return 1
  read -r mode slots expiry width extra < "$control" || return 1
  if [[ $mode == use && $expiry =~ ^pr-[1-9][0-9]*$ ]]; then
    local cache="$GITHUB_WORKSPACE/writer-$expiry.until"
    [[ -r $cache ]] && read -r expiry < "$cache" || return 1
  fi
  now=${EPOCHSECONDS:-$(date -u +%s)}
  [[ $slots =~ ^[1-9][0-9]?$ && $expiry =~ ^[1-9][0-9]{9}$ && -z $extra ]] &&
    (( slot <= slots && now < expiry )) || return 1
  case "$mode" in
    shadow) [[ -z $width ]] || return 1 ;;
    use)
      [[ ${OMA_DEDICATED_WRITER_STORE:-} == 1 && ${width:-32} =~ ^(32|48|64)$ ]] &&
        read -r grant < "$GITHUB_WORKSPACE/writer-publisher-ready" &&
        [[ $grant =~ ^[1-9][0-9]{9}$ ]] && (( now < grant )) || return 1 ;;
    *) return 1 ;;
  esac
  printf "%s\n" "$mode"
}
# GitHub has already advertised this exact main. If the dispatcher's checkout
# has it, transfer the delta locally. Do not follow a moved HEAD, share refs
# or leave a dependency on objects a future base gc could drop. A busy
# refresh, a stale dispatcher or a failed local transfer keeps the origin path.
local_lint_main() (
  local sha=$1 root=${GITHUB_WORKSPACE:-}
  [[ $root == /* && $sha =~ ^[0-9a-f]{40}$ && -d $root/base/.git &&
     -f $root/base.lock && ! base -ef $root/base && ${MERGER_LOCAL_LINT:-1} == 1 ]] || return 1
  exec 7>> "$root/base.lock" || return 1
  flock -s -n 7 &&
    [[ $(git -C "$root/base" rev-parse --verify HEAD) == "$sha" ]] &&
    timeout -k 1 6 git -C base fetch -q --no-tags --no-recurse-submodules --no-write-fetch-head \
      --no-auto-maintenance --depth=1 "file://$root/base" "$sha" &&
    git --no-lazy-fetch -C base cat-file -e "$sha^{commit}"
)
WRITER_ADMISSION=""
if [ "$VERDICT" = "accepted" ]; then
  # The files API can supply the diff even when we already fetched the head.
  # Read only this immutable blob, never a worktree copy. On a failed read
  # retry the review without first fetching a moving main or installing bytes.
  if git --no-lazy-fetch -C base cat-file blob "$HEAD_SHA:$FPATH" > checked.lean 2>/dev/null; then
    tick bloblocal
  elif [[ ${PROJECTED_FILES:-0} == 1 && $MODE == new ]] &&
      python3 -I base/tools/review_patch.py --projection "$REPO" "$PR" "$HEAD_SHA" "$FPATH" \
        <<< "$REVIEW_TREE" > checked.lean; then
    tick blobprojected
  # A complete addition in the REST diff can be reused only when the
  # existing metadata read independently pins this exact regular blob.
  # A miss, including a partial write, goes through the pinned Contents read.
  elif [[ $REST_FILES == 1 && $MODE == new && -n $REVIEW_TREE ]] &&
      python3 -I base/tools/review_patch.py "$REPO" "$PR" "$HEAD_SHA" "$FPATH" \
        <<< "$REVIEW_TREE" > checked.lean; then
    tick blobpatch
  else
    tick blobapi
    gh api "repos/$REPO/contents/$FPATH?ref=$HEAD_SHA" --jq .content > checked.b64
    base64 -d < checked.b64 > checked.lean
    tick blobready
  fi
  WRITER_ADMISSION=$(writer_admission_mode) || WRITER_ADMISSION=""
  # main moves every few seconds (merges): lint against its latest statements, reductions and catalogue, so a proof of a
  # problem whose statement was merged minutes ago is not refused for a missing statement
  lint_base_ready=0; lint_main=""
  # The files API fallback can also have the current main on disk.
  # Use only an exact, successful live advertisement and a local commit.
  # A previous merge ref's first parent alone cannot authorize reuse.
  if { advertised=$(python3 -I base/tools/verify_writer_head.py --group refs/heads/main 2>/dev/null) ||
       { declare -F verified_lint_main >/dev/null && advertised=$(verified_lint_main 2>/dev/null) && tick lintrefapi; }; } &&
      candidate=${advertised%%$'\t'*} && [[ $candidate =~ ^[0-9a-f]{40}$ && $advertised == "$candidate"$'\t'refs/heads/main ]]; then
    if git --no-lazy-fetch -C base cat-file -e "$candidate^{commit}" 2>/dev/null; then
      lint_main=$candidate; tick lintreuse
    elif local_lint_main "$candidate" 2>/dev/null; then
      lint_main=$candidate; tick lintlocal
    fi
  fi
  if [[ -z $lint_main ]] && git -C base fetch -q --no-tags --depth 1 origin main 2>/dev/null; then
    lint_main=$(git -C base rev-parse --verify 'FETCH_HEAD^{commit}') || lint_main=""
    tick lintremote
  fi
  if [[ -n $lint_main ]]; then
    git -C base checkout -q "$lint_main" -- statements reductions data 2>/dev/null && lint_base_ready=1
    if git -C base checkout -q "$lint_main" -- content/proposals 2>/dev/null && [[ -n $WRITER_ADMISSION ]] && (( lint_base_ready )); then
      printf '%s\n' "$lint_main" > writer-lint-base
    fi
  fi
  mkdir -p "base/$(dirname "$FPATH")"
  if [ "$MODE" = replace ]; then
    # Shortest-proof rule, re-checked here with trusted code: the proof on main right now against the checked one.
    if [ "$GITREF" = 1 ] && git -C base show "$(cat mergebase.txt):$FPATH" > old.lean 2>/dev/null; then :; else
      gh api "repos/$REPO/contents/$FPATH?ref=main" --jq .content | base64 -d > old.lean
    fi
  fi
  cp checked.lean "base/$FPATH"
  if [ "$MODE" = replace ]; then
    read -r RES NEWLEN OLDLEN < <(python3 -I base/tools/prooflen.py old.lean "base/$FPATH")
    if [ "$RES" != shorter ]; then
      VERDICT=rejected; REASON="already proved: \`$FPATH\` is on main; a new proof replaces it only if it is at least 5% and 20 characters shorter, comments and spaces not counted (yours: $NEWLEN, current: $OLDLEN)"
    fi
  fi
tick lintprep
  if [ "$VERDICT" != accepted ]; then :
  elif ! trusted_lint; then
    VERDICT=rejected; REASON="lint (trusted re-check): $(python3 -I -c 'import json,os;print("; ".join(json.load(open(os.environ.get("RELINT","/tmp/relint.json")))["errors"]))')"
  elif [[ $MODE == new ]] && ! grandfathered && filed_before_prerequisite accepted; then
    # Opened before its statement or reduction was merged, pushed again after (#143154): checked here, at its merge turn.
    PREFILED=1; VERDICT=rejected
    REASON="filed before its prerequisite \`$PREREQ\` statement/reduction was merged; open a new pull request once it is on main"
  else
    POL=$(python3 -I -c 'import json,os;print(json.load(open(os.environ.get("RELINT","/tmp/relint.json")))["polarity"])')
    KIND=$(python3 -I -c 'import json,os;d=json.load(open(os.environ.get("RELINT","/tmp/relint.json")));print(d["type"] if d["type"] in ("reduction","statement") else d["kind"])')
  fi
fi
tick lint
case "$VERDICT" in
  accepted)
    # Site submissions, step 3 (tools/site_receipt.sh; switch .github/merger-site-yield on main, off by default): an
    # earlier receipt of the site on the same path, from another author, goes first while the site's live switch is on.
    # Held, not rejected: the run is not marked done (order_hold.flag) and the merger asks again later, with a growing
    # wait (merger_loop.sh, sitehold/); one waiting comment per pull request. A failed read always holds (as "busy"
    # while the live switch is not known); only the switch off on main lets everything go.
    if source "$(dirname "${BASH_SOURCE[0]}")/site_receipt.sh" &&
       site_yield_on "${GITHUB_WORKSPACE:-.}/base/.github/merger-site-yield"; then
      tick siteyield
      SITE_HOLD="" SITE_RECEIPT="" SITE_RC=0
      SITE_RECEIPT=$(site_receipt_check "$FPATH" "$(jq -r '.user.login // empty' pr.json)" \
                     "$(jq -r '.created_at // empty' pr.json)") || SITE_RC=$?
      if (( SITE_RC == 2 )); then   # the site's rate limit (429) or busy: unknown, asked again soon (merger_loop.sh)
        SITE_HOLD="held: site receipt check busy for $FPATH (the site answered 429 or is busy, or gave no answer while its live switch is not known), asked again soon"
      elif (( SITE_RC != 0 )); then
        SITE_HOLD="held: site receipt check failed for $FPATH (live switch on), asked again later"
      elif [[ $SITE_RECEIPT == earlier\ * ]]; then
        read -r _ SITE_SEQ SITE_AT <<< "$SITE_RECEIPT"
        SITE_HOLD="held: site receipt $SITE_SEQ ($SITE_AT) has $FPATH before this pull request"
        site_receipt_comment_once "$PR" "Waiting: an earlier submission received by the site (receipt $SITE_SEQ, [/r/$SITE_SEQ](${OMA_SITE:-https://lefttosolve.com}/r/$SITE_SEQ)) has \`$FPATH\` too, received $SITE_AT, before this pull request was opened. It goes first: once it lands, this file is on main and this pull request cannot merge; if it is rejected, this pull request is merged in its turn. Nothing to do for now; this is said once."
      fi
      if [[ -n $SITE_HOLD ]]; then
        if [[ -n ${OMA_ORDER_TICKET:-} ]]; then
          { printf 'none\n' > "$OMA_ORDER_TICKET.path.tmp" && mv -- "$OMA_ORDER_TICKET.path.tmp" "$OMA_ORDER_TICKET.path"; } || true
        fi
        touch order_hold.flag; echo "$SITE_HOLD"; exit 0
      fi
    fi
    # A review that leaves without a decision after its path is known keeps its file turn (tools/merger_turn.py
    # writer), so no younger review of the same path passes it before its retry settles (finish_ordered_review).
    save_writer_turn() {
      [[ -n ${OMA_WRITER_TURN:-} && $PR =~ ^[1-9][0-9]{0,8}$ && -n $FPATH ]] || return 0
      mkdir -p -- "${OMA_WRITER_TURN%/*}" && printf '%s\t%s\n' "$PR" "$FPATH" > "$OMA_WRITER_TURN.tmp" &&
        mv -- "$OMA_WRITER_TURN.tmp" "$OMA_WRITER_TURN" || true
    }
    # Already on main (9 Dec): a new file that the main read for lint already lists can only end as "already on
    # main" (or as this pull request's own earlier landing, found below). Decide it now instead of after the file-order
    # wait and a group turn: such reviews took ~12% of slot time. Only an exact listing in that main's tree counts
    # (no lazy fetch); any doubt, a durable-writer offer or MERGER_EARLY_ON_MAIN=0 takes the usual path.
    EARLY_ON_MAIN=0
    if [[ ${MODE:-} == new && -n ${lint_main:-} && -z ${WRITER_ADMISSION:-} && ${MERGER_EARLY_ON_MAIN:-1} == 1 ]] &&
       ! [[ ${OMA_DEDICATED_WRITER_STORE:-} == 1 && -n ${GITHUB_WORKSPACE:-} &&
            ( -e $GITHUB_WORKSPACE/writer-has-claims || -e $GITHUB_WORKSPACE/writer-block-main ) ]] &&
       [[ $(GIT_NO_LAZY_FETCH=1 git -C base ls-tree --name-only "$lint_main" -- "$FPATH" 2>/dev/null) == "$FPATH" ]]; then
      EARLY_ON_MAIN=1; tick earlyonmain
      if [[ -n ${OMA_ORDER_TICKET:-} ]]; then
        { printf 'none\n' > "$OMA_ORDER_TICKET.path.tmp" && mv -- "$OMA_ORDER_TICKET.path.tmp" "$OMA_ORDER_TICKET.path"; } || true
      fi
    fi
    if (( ! ${EARLY_ON_MAIN:-0} )) && [[ -n ${OMA_ORDER_TICKET:-} && ${OMA_ORDER_MODE:-off} != off ]]; then
      tick orderstart
      if ORDER_RESULT=$(python3 -I base/tools/merger_turn.py "$OMA_ORDER_MODE" "$OMA_ORDER_TICKET" "$FPATH"); then
        tick "order$ORDER_RESULT"
        if [[ "$OMA_ORDER_MODE" != observe && "$ORDER_RESULT" != clear && -n ${GITHUB_WORKSPACE:-} ]]; then
          HOLD="$GITHUB_WORKSPACE/base/tools/merger_hold.txt"
          if [[ -s "$HOLD" ]] && grep -qx "$PR" <(sed 's/#.*//; s/[^0-9]//g' "$HOLD"); then
            touch order_hold.flag; echo "held before merge"; exit 0
          fi
        fi
        # Waited behind an earlier review of the same file (12 Dec 13:30-15:24Z: 72 of 87 such reviews then ended
        # "already on main", ~5 min later, after a group turn): read the file at the LIVE main now (one ls-remote, one
        # contents read of that exact commit, App token through the gh wrapper) and decide it here when it is listed
        # there. Any doubt (a read that fails, a 404, budget_low, a durable-writer offer, MERGER_POST_ORDER_ON_MAIN=0 or
        # the control file $GITHUB_WORKSPACE/base/.github/merger-post-order-on-main saying "off"): the usual path.
        post_ctl=""; read -r post_ctl 2>/dev/null < "${GITHUB_WORKSPACE:-.}/base/.github/merger-post-order-on-main" || :
        if [[ $ORDER_RESULT == same && $OMA_ORDER_MODE != observe && ${MODE:-} == new && -z ${WRITER_ADMISSION:-} &&
              ${MERGER_POST_ORDER_ON_MAIN:-1} == 1 && ${post_ctl,,} != off* && ! -e ${GITHUB_WORKSPACE:-.}/budget_low ]] &&
           ! [[ ${OMA_DEDICATED_WRITER_STORE:-} == 1 && -n ${GITHUB_WORKSPACE:-} &&
                ( -e $GITHUB_WORKSPACE/writer-has-claims || -e $GITHUB_WORKSPACE/writer-block-main ) ]] &&
           post_live=$(timeout -k 1 15 git -C base ls-remote --refs --heads origin refs/heads/main 2>/dev/null | cut -f1) &&
           [[ $post_live =~ ^[0-9a-f]{40}$ ]] &&
           post_enc=$(jq -rn --arg p "$FPATH" '$p | split("/") | map(@uri) | join("/")') &&
           post_path=$(timeout -k 1 20 bash -c 'gh "$@"' _ api "repos/$REPO/contents/$post_enc?ref=$post_live" --jq '.type + " " + .path' 2>/dev/null) &&
           [[ $post_path == "file $FPATH" ]]; then
          EARLY_ON_MAIN=1; lint_main=$post_live; tick postorderonmain
          { printf 'none\n' > "$OMA_ORDER_TICKET.path.tmp" && mv -- "$OMA_ORDER_TICKET.path.tmp" "$OMA_ORDER_TICKET.path"; } || true
        fi
      elif [[ "$OMA_ORDER_MODE" = observe ]]; then tick orderunavailable
      else
        # Gave up the turn (MERGER_ORDER_WAIT): its live lease goes, so keep its file turn until this row's retry
        # settles (tools/merger_order.sh finish_ordered_review), or a younger review of the same path could merge first.
        save_writer_turn
        tick orderstop; exit 1
      fi
    fi
    # A timed-out older writer may have released its live lease. Its saved
    # turn remains until the original trusted review makes a decision.
    if (( ! ${EARLY_ON_MAIN:-0} )) && [[ -n ${OMA_WRITER_TURN:-} && -d ${OMA_WRITER_TURN%/*} ]] &&
       ! python3 -I base/tools/merger_turn.py writer "${OMA_WRITER_TURN%/*}" "$PR" "$FPATH"; then
      echo "waiting for an older checked writer on $FPATH"
      save_writer_turn   # keep this review's place too, or a younger one could pass it while it waits for a retry
      exit 1
    fi
    if [[ ${OMA_DEDICATED_WRITER_STORE:-} == 1 &&
          ( -e $GITHUB_WORKSPACE/writer-has-claims || -e $GITHUB_WORKSPACE/writer-block-main || $WRITER_ADMISSION == use ) ]]; then
      # An unconfirmed offer may have committed. Keep the original row and
      # its existing file turn until the publisher or ordinary retry settles it.
      writer_state=$(python3 -I base/tools/writer_admission.py state "$PR" "$HEAD_SHA" "$FPATH") || exit 1
      case "$writer_state" in
        pending) touch writer-pending.flag; tick admissionpending; exit 0 ;;
        merged) tick admissionmerged; exit 0 ;;
        blocked) tick admissionblocked; exit 1 ;;
        ordinary) ;;
        *) exit 1 ;;
      esac
    fi
    if [[ -n $WRITER_ADMISSION && $(writer_admission_mode) != "$WRITER_ADMISSION" && $WRITER_ADMISSION == use ]]; then
      exit 1
    fi
    if [[ -n $WRITER_ADMISSION && $(writer_admission_mode) == "$WRITER_ADMISSION" ]] &&
        jq -e '.draft == false' pr.json >/dev/null; then
      if [[ $WRITER_ADMISSION == shadow ]]; then
        if python3 -I base/tools/writer_admission.py inspect "$PWD" "$OMA_ORDER_ROW" "$PR" "$HEAD_SHA" \
            "$FPATH" "$MODE" "${RELINT:-/tmp/relint.json}" >/dev/null; then
          tick admissionshadow
        else
          tick admissiondeferred
        fi
      elif [[ -z ${OMA_WRITER_TURN:-} ]] || ! {
        mkdir -p -- "${OMA_WRITER_TURN%/*}" && printf '%s\t%s\n' "$PR" "$FPATH" > "$OMA_WRITER_TURN.tmp" &&
          mv -- "$OMA_WRITER_TURN.tmp" "$OMA_WRITER_TURN";
      }; then
        exit 1
      else
        status=$(python3 -I base/tools/writer_admission.py offer "$PWD" "$OMA_ORDER_ROW" "$PR" "$HEAD_SHA" \
                   "$FPATH" "$MODE" "${RELINT:-/tmp/relint.json}" 128) || exit 1
        case "$status" in
          acknowledged|conflict) touch writer-pending.flag; tick admissionpending; exit 0 ;;
          merged) tick admissionmerged; exit 0 ;;
        closed|full) exit 1 ;;  # Keep the original row retryable while admission is paused.
        retry) ;;      # This head was transferred to the ordinary review journal.
          *) exit 1 ;;
        esac
      fi
    fi
    # Everything Lean accepts is merged and credited at once (no human gate). A proof of an open problem shows
    # on the site as "proof accepted, statement being verified" until its formal statement is checked against
    # the original problem (content/open_review.json); a statement merged here is checked the same way.
    if [ "$MODE" = replace ]; then
      MSG="**ACCEPTED: shorter proof** of \`$PID\` ($NEWLEN characters against $OLDLEN, comments and spaces not counted). Merged: it replaces the previous proof, and you are credited with the shortest proof of this problem (the first solve stays with whoever proved it first). [Run]($RUN_URL)"
    elif [ "$KIND" = "statement" ]; then
      MSG="**ACCEPTED: the statement compiles.** Merged now: \`$PID\` becomes provable by everyone, and the formalization is credited to you. Its faithfulness to the source is checked separately; a statement found unfaithful is corrected and its proofs are labelled accordingly. [Run]($RUN_URL)"
    elif [ "$KIND" = "open" ]; then
      MSG="**ACCEPTED by the Lean checker** ($POL of \`$PID\`). Merged and credited now. On the site it shows as *proof accepted, statement being verified* until the formal statement is checked against the original problem (a mistranslated statement is the usual reason an open problem falls easily); then it counts as an open problem solved. [Run]($RUN_URL)"
    else
      MSG="**ACCEPTED** ($POL of \`$PID\`): ${REASON:-the Lean kernel accepted it and its axioms passed the audit}. Merged and credited. [Run]($RUN_URL)"
    fi
    if jq -e '.labels | map(.name) | index("needs-human-review")' pr.json >/dev/null; then
      gh api -X DELETE "repos/$REPO/issues/$PR/labels/needs-human-review" >/dev/null 2>&1 || true
    fi
    {
      MERGED=0; GMRC=1; OUT=""
      (( ! ${EARLY_ON_MAIN:-0} )) || GMRC=2
      gitmerge() {
        local ready=no
        jq -e '.draft == false' pr.json >/dev/null && ready=yes
        PR="$PR" HEAD_SHA="$HEAD_SHA" FPATH="$FPATH" MODE="$MODE" OMA_WRITER_READY="$ready" OMA_VERDICT_T0="$T0" \
          TITLE="$(jq -r '.title // ""' pr.json)" bash base/tools/git_merge.sh 2> git_merge.log
      }
      # Merge by git first while tools/merge_by_git is on main (delete that one file to go back to the merge API):
      # tools/git_merge.sh pushes one commit on main that adds exactly the checked file of the pinned head, with the
      # head as second parent so GitHub marks the pull request merged, after the duplicate and shortest-proof rules
      # against main at push time. No API call, where the merge API costs one or two and refuses some pull requests.
      # The merged pull request is then the verdict: no comment. Exit 2 there: a rule says no (handled below); any
      # other failure falls back to the merge API.
      if [ -f base/tools/merge_by_git ] && [ -f base/tools/git_merge.sh ]; then
        tick premerge
        if (( ${EARLY_ON_MAIN:-0} )); then
          GMRC=2; echo "already on main ($FPATH listed at $lint_main)" > git_merge.log; echo "git merge (2): already on main, seen before the group turn"
        elif GM="$(gitmerge)"; then MERGED=1; MERGE_SHA="$GM"; echo "merged by git: $GM"; else GMRC=$?; echo "git merge ($GMRC): $(tail -c 300 git_merge.log)"; fi
      fi
      if [ "$GMRC" = 3 ]; then exit 1; fi  # The original review row stays available after a deferred grouped push.
      if [ "$MERGED" = 0 ] && [ "$GMRC" != 2 ]; then
      if [[ ${OMA_WRITER_SPACING:-} != 1 && ${REMERGE:-0} == 0 ]]; then comment "$MSG"; fi
      # Many verdicts merge at once: GitHub refuses a merge when main moved a moment before ("Base branch
      # was modified"). That is a race, not a rejection: retry once after a random pause. Every attempt makes GitHub
      # build a merge under the repository's write lock, and a refused merge comes back later anyway (remerge.flag,
      # below), so two attempts, not eight. While tools/merge_by_git is on main this is only the fallback after a
      # failed merge by git.
      # GitHub never merges a draft: an accepted draft is marked ready first.
      if [ "$(jq -r .draft pr.json)" = "true" ]; then
        gh pr ready "$PR" --repo "$REPO" || true
      fi
      MERGE_API_TRIES=2
      for (( TRY = 1; TRY <= MERGE_API_TRIES; TRY++ )); do
        if [[ ${OMA_WRITER_SPACING:-} == 1 && -n ${OMA_ORDER_ROW:-} &&
              -e ${OMA_ORDER_ROW%/*}/.graphql-merge/${OMA_ORDER_ROW##*/} ]]; then
          HTTP_RC=0
          OUT="$(writer_api_merge pr merge "$PR" --repo "$REPO" --squash --match-head-commit "$HEAD_SHA" 2>&1)" || HTTP_RC=$?
          if [[ $HTTP_RC == 75 ]]; then exit 1; fi
          if [[ $HTTP_RC == 0 ]]; then MERGED=1; break; fi
          echo "merge attempt $TRY: $OUT"
          break
        fi
                # REST first (its answer carries the merge commit and it spares the small GraphQL budget); when it answers
        # "Resource not accessible by integration", as it does for many of these pull requests, gh pr merge (GraphQL).
        HTTP_RC=0
        if OUT="$(writer_api_merge api -X PUT "repos/$REPO/pulls/$PR/merge" -f merge_method=squash -f sha="$HEAD_SHA" 2>&1)"; then
          MERGED=1; MERGE_SHA="$(printf '%s' "$OUT" | jq -r '.sha // empty' 2>/dev/null || true)"; break
        else HTTP_RC=$?; fi
        if [[ $HTTP_RC == 75 ]]; then exit 1; fi
        if printf '%s' "$OUT" | grep -q "not accessible by integration"; then
          if [[ ${OMA_WRITER_SPACING:-} == 1 ]]; then
            # The REST attempt consumed this window. Use the usual GraphQL
            # fallback on the next exact review rather than repeating REST.
            if [[ -n ${OMA_ORDER_ROW:-} ]] && mkdir -p "${OMA_ORDER_ROW%/*}/.graphql-merge"; then
              touch "${OMA_ORDER_ROW%/*}/.graphql-merge/${OMA_ORDER_ROW##*/}"
            fi
            exit 1
          fi
          HTTP_RC=0
          OUT="$(writer_api_merge pr merge "$PR" --repo "$REPO" --squash --match-head-commit "$HEAD_SHA" 2>&1)" || HTTP_RC=$?
          if [[ $HTTP_RC == 75 ]]; then exit 1; fi
          if [[ $HTTP_RC == 0 ]]; then
            # GitHub's REST answer can lag behind a GraphQL merge.
            MERGE_SHA="$(git -C base fetch -q --no-tags --depth 100 origin main 2>/dev/null && git -C base log -100 --format='%H %s' FETCH_HEAD | grep -m1 -E " \(#$PR\)\$" | cut -d' ' -f1 || true)"
            MERGED=1; break
          fi
        fi
        echo "merge attempt $TRY: $OUT"
        echo "$OUT" | grep -qiE "base branch was modified|try the merge again|is not mergeable|still a draft|timeout|502|503" || break
        (( TRY < MERGE_API_TRIES )) || break
        sleep $(( (RANDOM % 20) + 5 * TRY ))
      done
      # Both merge APIs refuse this token for some pull requests ("Resource not accessible by integration": #7514,
      # #7562, #7031 stayed open for a day): the same merge by git, if not tried above.
      if [ "$MERGED" = 0 ] && [ ! -f base/tools/merge_by_git ] && printf '%s' "$OUT" | grep -q "not accessible by integration" && [ -f base/tools/git_merge.sh ]; then
        if GM="$(gitmerge)"; then MERGED=1; MERGE_SHA="$GM"; echo "merged by git: $GM"; else GMRC=$?; echo "git merge ($GMRC): $(tail -c 300 git_merge.log)"; fi
      fi
      fi
      if [ "$GMRC" = 3 ]; then exit 1; fi
      # A group push that GitHub answered with 503/429 or a transport error can still have landed, and the fallback then
      # finds the file on main and stops for a rule ("already on main", or "not shorter" for a replacement): 4,566 merged
      # pull requests were told "merged first" and left uncredited (25 Nov - 1 Dec). Recognise this pull request's OWN
      # landed commit by git, never by GitHub's merged flag (it lags, and it is also set on another pull request with the
      # same head): a commit on main's first-parent chain (never inside a merged head's own history) titled "... (#PR)" with exactly two parents, the second this pinned head, changing
      # exactly this file. Any doubt (fetch failed, not found) keeps the rule outcome.
      # The first-parent chain is read from the shared commits-only graph (main_graph: seconds, a few MB), and only the
      # one candidate commit is fetched for its trees (--depth 2). A --depth 1000 fetch of main into base (a full
      # checkout) also pulls the trees and blobs of every merged head 1000 levels down: it never finished in 120 s
      # (1 Dec: >300 s and >700 MB even without blobs), so no pull request was ever recognised, and each try loaded GitHub.
      if [ "$MERGED" = 0 ] && [ "$GMRC" = 2 ]; then
        LANDED=""
        if LMAIN=$(timeout 30 git -C base ls-remote --heads origin refs/heads/main 2>/dev/null | cut -f1) &&
           [[ $LMAIN =~ ^[0-9a-f]{40}$ ]] && main_graph "$LMAIN"; then
          while IFS=$'\t' read -r LC LP LS; do
            [[ $LS == *" (#$PR)" ]] || continue
            read -r LP1 LP2 LP3 <<< "$LP"
            if [[ -n ${LP2:-} && -z ${LP3:-} && $LP2 == "$HEAD_SHA" ]] &&
               timeout 60 git -C base fetch -q --no-tags --depth 2 origin "$LC" 2>/dev/null &&
               [[ "$(git -C base diff --name-only "$LP1" "$LC" 2>/dev/null || true)" == "$FPATH" ]]; then
              LANDED=$LC
            fi
            break
          done < <(git --no-lazy-fetch -C "$HEAD_GRAPH" log --first-parent -1000 --format='%H%x09%P%x09%s' "$LMAIN" 2>/dev/null || true)
        fi
        if [[ -n $LANDED ]]; then
          MERGED=1; MERGE_SHA="$LANDED"; touch merged-earlier.flag
          echo "merged by git (earlier grouped push): $LANDED"
        else
          echo "no landed commit of #$PR found on main (rule outcome kept)"
        fi
      fi
      if [ "$MERGED" = 1 ]; then
        tick merged
        # A merge made with GITHUB_TOKEN triggers no other workflow, so credit it here.
        if [[ -e writer-receipt.flag && -n ${CREDIT_RETRY_FILE:-} ]]; then
          CREDIT_FILES=files.json CREDIT_PR=pr.json MERGE_SHA="$MERGE_SHA" bash base/tools/credit.sh "$PR" > credit-result.txt || true
          if jq -e '.ok == true' credit-result.txt >/dev/null 2>&1; then
            printf 'done %s %s %s\n' "$PR" "$HEAD_SHA" "$MERGE_SHA" >> "${CREDIT_RETRY_FILE%/*}/credit_attempts.log"
          fi
        else
          CREDIT_FILES=files.json CREDIT_PR=pr.json MERGE_SHA="${MERGE_SHA:-}" bash base/tools/credit.sh "$PR" || true
        fi
      elif [ "$GMRC" = 2 ] && grep -q "not shorter" git_merge.log; then
        printf 'a shorter proof was merged first\n' > reason.txt
        comment "Not merged: a proof of \`$PID\` at least as short was merged on main meanwhile (the shortest-proof rule is checked again when merging). This pull request can never merge: please close it. Every open pull request costs GitHub work on every merge, for everyone."
      elif [ "$GMRC" = 2 ] || { [ "$MODE" = new ] && gh api "repos/$REPO/contents/$FPATH?ref=main" >/dev/null 2>&1; }; then
        printf 'already on main: another proof of this problem was merged first\n' > reason.txt
        comment "Not merged: \`$FPATH\` is already on main (someone else's proof was merged first). This pull request can never merge: please close it. Every open pull request costs GitHub work on every merge, for everyone."
      elif [ "${REMERGE:-0}" -lt 6 ]; then
        # a refused merge is retried by the merger a few minutes later (the check itself is not re-run)
        touch remerge.flag
        if [ "${REMERGE:-0}" = 0 ]; then comment "Accepted. GitHub refused the merge for now (${OUT:0:160}); the merge is retried automatically in a few minutes, nothing for you to do."; fi
      else
        comment "Accepted, but GitHub kept refusing the merge (${OUT:0:200}). A maintainer will merge it; nothing for you to do."
      fi
    } ;;
  rejected) printf '%s\n' "$REASON" > reason.txt   # for the merger: the submission status on the site
    if [[ $PREFILED == 1 ]]; then
      # Final: labelled (the decision follows the pull request, not the head), explained once, closed.
      gh api "repos/$REPO/issues/$PR/labels" -f "labels[]=$PREFILED_LABEL" >/dev/null 2>&1 || true
      comment "**REJECTED for good**: this proof was $REASON. A proof may be filed only once its statement (or, for a step, its reduction) is on main; pushing to this pull request does not reopen it. [Run]($RUN_URL)" || true
      gh api -X PATCH "repos/$REPO/pulls/$PR" -f state=closed >/dev/null
      echo "REJECTED for good (filed early): labelled $PREFILED_LABEL and closed"
      exit 0
    fi
    # GitHub allows about 80 comments a minute and 500 an hour (secondary rate limit, whatever the token): rejection
    # comments share one gate on the runner, one per 8 seconds. Over it, a check-proof rejection is shown by its red
    # check, and every rejection (batch ones too) shows its reason on the site (reason.txt), without a comment.
    # (Batch rejections used to wait for a later pass; they came back every 90 s and took most of the slots.)
    if comment_gate; then
      UPDATE_GUIDANCE=""
      case "$REASON" in
        "already proved: "*|*"has no Lean statement yet: send statements/"*|*"a step needs its reduction merged first: wait for reductions/"*)
          printf -v UPDATE_GUIDANCE '\n\nIf your agent is using an older copy of `tools/oma.sh`, sync its checkout with upstream main before filing again. [Submission instructions](%s/join.txt).' "${OMA_SITE:-https://lefttosolve.com}" ;;
      esac
      comment "**REJECTED**: $REASON. Push a fixed file to this pull request, or, if you will not fix it, please close it: every open pull request costs GitHub work on every merge, for everyone. [Run]($RUN_URL)$UPDATE_GUIDANCE"
    else
      echo "REJECTED without a comment (gate): the check and the site show it"
    fi ;;
  *)
    # A fault is ours (a download that failed, a runner problem): re-run the same check, up to 3 attempts.
    if [ "${RUN_ATTEMPT:-1}" -lt 3 ] && gh api -X POST "repos/$REPO/actions/runs/$RUN_ID/rerun" >/dev/null; then
      touch rerun.flag
      comment "**FAULT** (our side, not your proof): $REASON. Re-running the check automatically (attempt $((RUN_ATTEMPT + 1)) of 3). [Run]($RUN_URL)"
    else
      # Reporting an infrastructure fault does not settle a new proof.
      if [[ $MODE == new && $FPATH == proofs/* ]]; then touch proof-fault.flag; fi
      comment "**FAULT** (our side, not your proof): $REASON. Three attempts failed; a maintainer has been notified. Pushing any new commit also re-runs the check. [Run]($RUN_URL)"
    fi ;;
esac
