#!/usr/bin/env bash
# Submissions received by the site (phase 2; lib/submitcore.ts, app/api/queue): the batch job takes the next files from
# the site's queue (oldest receipt first, whole submissions), checks each one as it checks a batch's file (the one-file
# rules, the shortest-proof rule, the trusted lint and the Lean check in the sandbox: tools/batch_check.sh commit), keeps
# the same filing order (an earlier open pull request or batch from another author goes first, by when it was opened
# against when the file was received; between receipts, receipt order), and lands the accepted files in ONE commit on
# main ("[site] N files", a Receipt: line (number, path, author, entry hash) and a Submitted-by: line for each). Then it tells the site each file's outcome and
# credits each author under the receipt's link (/r/<seq>), the same 48-hour hold applying (a proof of a statement that
# reached main less than 48 hours earlier, by any path, is credited once the statement is 48 hours old and unflagged).
# Nothing happens while the site is not live.
#   site_batch.sh           one claim: check, land, report, credit
#   site_batch.sh --release <seq>   a maintainer's action (batch-pr.yml's site_release input): a receipt quarantined
#                           for lapsed claims (lib/submitstore.ts LAPSES_*) back to the queue, with the other
#                           quarantined receipts of its submission
#   site_batch.sh --main-sync   the site's index of main only, full loads included (tools/batch_pr.sh, with the sweeps;
#                           see "the site's index of main" below)
#   site_batch.sh --sweep   credit still owed (not recorded yet, held and now due, or withheld by a review flag); credit
#                           the ledger refuses for good (unknown problem, bad reduction...) is "refused", never sent again
# Needs: REPO, WS (the batch job's checkout of main, with history; this script moves its HEAD), BC (work dir), GH_TOKEN
# (the push), a GitHub OIDC token (GitHub Actions' id-token, or SITE_OIDC), and for the Lean check OMA_FC and ELAN_HOME
# (as tools/batch_pr.sh). Optional: OMA_SITE (https://lefttosolve.com), SITE_BATCH_MAX (files per claim, 100; 0: none), LANES
# (2), HOLD_HOURS (48), ORDER_MARGIN (1800 s), CHECK (default tools/batch_check.sh), BATCH_PUSH_GAP/BATCH_PUSH_STAMP,
# SITE_PUSH_MAX (push attempts per run, 60), SITE_TRANSIENT_TRIES (tries of a push failing with a server or network
# error, 3), SITE_PROBE_REF (prefix of the probe's refs, refs/heads/site-batch-probe; "none": no probe), SITE_PROBES
# (probes per run, 8), SITE_MISSING_HOLD (1, the default: a receipt waits for an earlier open batch the map lists as
# unread, <map>.missing, when the map is complete this pass; 0: that is only logged, "would hold"; while the map is
# partial, <map>.partial, an unread batch is only logged too, as a batch the loop's own map does not cover; a batch
# that cannot land, <map>.nohead, is always only logged), SITE_MISSING_HOLD_HOURS (120: a receipt received longer ago than that is no longer held by an unread batch,
# unless the map is partial this pass),
# SITE_RENEW_SECONDS (the claim's lease renewed this often while the run lasts, 600), SITE_ORDER_RETRY_SECONDS (a file
# behind an earlier open pull request or batch is tried again after this long, 7200; at least 900). Run it more often than every 6
# hours (KEEP_GAP_HOURS, lib/submitstore.ts).
set -uo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
source "$ROOT/tools/batch_lib.sh" || { echo "cannot load tools/batch_lib.sh" >&2; exit 1; }
REPO="${REPO:?}"; WS="${WS:?}"; BC="${BC:?}"
SITE="${OMA_SITE:-https://lefttosolve.com}"; LANES="${LANES:-2}"; HOLD_HOURS="${HOLD_HOURS:-48}"
CHECK="${CHECK:-$ROOT/tools/batch_check.sh}"
G=(git -C "$WS")
SUB_RE="^(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean$"
# the identity of this job's landing commits on main (author and committer), and their subject: a commit is taken as
# one of its landings (its Receipt: lines believed) only when all of these match and it has a single parent
BOT_NAME="github-actions[bot]"; BOT_EMAIL="41898282+github-actions[bot]@users.noreply.github.com"
mkdir -p "$BC" || exit 1
log() { echo "$(date -u +%H:%M:%S) $*" >&2; }
# on_tree <commit> <path>: 0 when <path> is in <commit>'s tree, 1 when it is not, 2 when that tree cannot be read; from
# the trees alone (git ls-tree). Never `cat-file -e <commit>:<path>` here: in the batch job's blob-less clone that
# fetches the blob from GitHub, and a failed fetch would read as "not there" (a replaced proof credited as a new solve,
# a filed-early proof let through, a prerequisite taken as missing); an unreadable tree is "unknown", never "absent".
on_tree() { local o; o=$("${G[@]}" ls-tree "$1" -- "$2" 2>/dev/null) || return 2; [[ -n $o ]]; }
die() { log "$1"; exit "${2:-1}"; }
# tree_ready <commit>: 0 when <commit>'s whole tree (every directory; files not needed) can be read here without a lazy
# fetch; fetches it once (one request: the root tree by id, blob-less, every directory under it) when it cannot. The
# rented work job clones tree-less (--filter=tree:0: every commit, no tree until read; 9 Dec on lefttosolve2's repo 5.7 s
# against 6m47s blob-less in run 48280995490): its GIT_NO_LAZY_FETCH reads (r_blob) need the tree fetched first. Checked
# against github.com 9 Dec: a reachable root tree id with blob:none and noop negotiation, 123 trees, 1.2 s (the same
# request git's own lazy fetch of a tree makes). In a blob-less clone every tree is already here: one local walk, no
# fetch. Noted in files of $BC (r_blob runs in command substitutions): a tree read once is not walked again, and a fetch
# that failed is not tried again (one request per commit, at most). Cut at 120 s and at the run's time left. Not an error
# when it fails: the reader that follows says "unreadable" as before (a deferral, never "absent")
tree_ready() {
  local c t k s=120
  c=$(GIT_NO_LAZY_FETCH=1 "${G[@]}" rev-parse -q --verify "$1^{commit}" 2>/dev/null) || return 1
  k="$BC/tree-ready.$(printf '%s' "${G[*]}" | cksum | cut -d' ' -f1).$c"
  [[ -e $k.ok ]] && return 0
  [[ -e $k.bad ]] && return 1
  if ! GIT_NO_LAZY_FETCH=1 "${G[@]}" ls-tree -r -d "$c" > /dev/null 2>&1; then
    # (the id from the commit object itself: rev-parse --verify <c>^{tree} wants the tree object, missing here)
    t=$(GIT_NO_LAZY_FETCH=1 "${G[@]}" log -1 --format=%T "$c" 2>/dev/null) && [[ $t =~ ^[0-9a-f]{40}$ ]] || return 1
    if (( ${deadline:-0} > 0 )); then s=$(( deadline - $(date +%s) )); (( s <= 120 )) || s=120; fi
    (( s >= 1 )) || return 1
    # (noop negotiation: no "have" walk over every commit of the clone)
    # (--recurse-submodules=no: no read of HEAD's .gitmodules first, itself a lazy fetch of HEAD's whole tree)
    timeout -k 5 "$s" "${G[@]}" -c fetch.negotiationAlgorithm=noop fetch -q --no-tags --no-write-fetch-head \
      --recurse-submodules=no --refmap= --filter=blob:none origin "$t" 2>/dev/null &&
      GIT_NO_LAZY_FETCH=1 "${G[@]}" ls-tree -r -d "$c" > /dev/null 2>&1 || { : > "$k.bad"; return 1; }
  fi
  : > "$k.ok"
}
# SITE_SPLIT (the site lane split, batch-pr.yml's site_claim, site_renew, site_land and site_final jobs and
# rented-lane.yml's work job: tools/site_split.sh says what each does): empty, one claim run whole, as before (nothing
# below changes then, and tools/site_split.sh is not read); claim, renew, work, land or release, that job's part of one
# claim
SPLIT=${SITE_SPLIT:-}
case $SPLIT in
  "") ;;
  claim|renew|work|land|release) source "$ROOT/tools/site_split.sh" || die "cannot load tools/site_split.sh" ;;
  *) die "SITE_SPLIT=$SPLIT: not claim, renew, work, land or release" ;;
esac

# --- the site --------------------------------------------------------------------------------------------------------
# (SITE_SPLIT=work, on the rented runner: the site is never called, not even read; renew, land and release: a claim made
# already, whatever the site says of its queue now, is renewed, landed or given back)
if [[ -z $SPLIT || $SPLIT == claim ]]; then
qstate=$(curl -sS -m 20 "$SITE/api/queue" 2>/dev/null) || qstate=""
live=$(jq -r '.live // false' <<< "$qstate" 2>/dev/null) || live=false
[[ $live == true ]] || { log "the site is not live: nothing to take"; exit 0; }
fi
token() {  # [$1: seconds at most, 30]
  if [[ -n ${SITE_OIDC:-} ]]; then printf '%s' "$SITE_OIDC"; return 0; fi   # (return 0: a bare return in an EXIT trap returns the exit status)
  [[ -n ${ACTIONS_ID_TOKEN_REQUEST_URL:-} ]] || return 1
  local m=${1:-30}; [[ $m =~ ^[0-9]+$ ]] && (( m >= 1 )) || m=1
  curl -sS -m "$m" -H "Authorization: bearer $ACTIONS_ID_TOKEN_REQUEST_TOKEN" "$ACTIONS_ID_TOKEN_REQUEST_URL&audience=lefttosolve.com" | jq -er '.value'
}
[[ $SPLIT == work ]] || token > /dev/null || die "no OIDC token: the site would refuse the job"
# A fresh token for every call: GitHub's tokens last minutes, and a claim's checks can take an hour.
queue_api() {  # $1: a JSON object (the action and its fields); prints the answer; fails unless HTTP 200
  # (the body reaches curl on its stdin and the token reaches jq in its environment: never in a command's arguments,
  # where the process list shows them and Linux refuses one longer than 128 KB)
  # (remote: while a wave lands in the time kept for the checks here, land_until, every call and pause is cut there: none
  # once it has passed; the renewal loops, started before it is ever set, never are)
  # Returns 3, not 1, when it was cut there before its tries were spent: no answer from the site, so its caller must not
  # read the failure as the site's (land_accepted: the renewal cut is not a lapsed lease).
  local out code=000 t oidc m cut=0 lu=${land_until:-0} ao="$BC/api.$BASHPID.out"   # (one file per process: the lease renewal calls it meanwhile)
  for t in 1 2 3; do
    m=60; if (( lu > 0 )); then m=$(( lu - $(date +%s) )); (( m > 60 )) && m=60; (( m >= 1 )) || { code="none (the time kept for the checks here)"; cut=1; break; }; fi
    if oidc=$(token "$(( m < 30 ? m : 30 ))"); then
      # (the token's own wait spent part of it: the call gets only what is left before land_until)
      if (( lu > 0 )); then m=$(( lu - $(date +%s) )); (( m > 60 )) && m=60; (( m >= 1 )) || { code="none (the time kept for the checks here)"; cut=1; break; }; fi
      out=$(OIDC="$oidc" jq -c '. + {oidc: env.OIDC}' <<< "$1" |
        curl -sS -m "$m" -o "$ao" -w '%{http_code}' -H 'Content-Type: application/json' --data-binary @- "$SITE/api/queue" 2>/dev/null) &&
        code=$out || code=000
      # (QA_MARK, the split claim's: an answer after a retry is marked, since it may repeat a claim still being taken)
      [[ $code == 200 ]] && {
        (( t == 1 )) || [[ -z ${QA_MARK:-} ]] || : > "$QA_MARK" || { log "the claim's retry mark could not be written ($QA_MARK)"; rm -f "$ao"; return 1; }
        cat "$ao"; rm -f "$ao"; return 0; }
      m=$(( 5 * t ))
      # (401: the site refused a valid token while it had no GitHub keys (lib/ghoidc.ts, up to 60 s before its fix):
      # tried again 30 s, then 60 s later, never at once)
      [[ $code == 401 ]] && m=$(( 30 * t ))
      # The desk returns Retry-After: 60 on this response. Back off acquisition only.
      # Never delay a lease renewal, give-back or report behind the claim cooldown.
      if [[ $code == 503 && -n ${QA_MARK:-} ]] && jq -e '.error == "desk_unavailable"' "$ao" >/dev/null 2>&1; then
        m=$(( 60 + RANDOM % 6 ))
      fi
    else m=5; code="000 (no OIDC token)"; rm -f "$ao"; fi
    (( t == 3 )) && break   # (the tries spent: no pause after the last one)
    # (its pause would reach land_until: cut there)
    if (( lu > 0 && $(date +%s) + m >= lu )); then code="$code, then none (the time kept for the checks here)"; cut=1; break; fi
    # (every failed try logged, the site's error code only (never the answer's text): a claim whose first try failed and
    # whose retry answers for the same claim id shows it)
    log "the site's queue ($(jq -r '.action // "?" | tostring | .[0:20]' <<< "$1" 2> /dev/null)): try $t of 3 failed, HTTP $code$(jq -r '.error // empty | strings | select(test("^[A-Za-z0-9_]{1,40}$")) | ": " + .' "$ao" 2> /dev/null): again in ${m}s"
    rm -f "$ao"
    sleep "$m"
  done
  log "the site's queue answered HTTP $code$(jq -r '.error // empty | strings | select(test("^[A-Za-z0-9_]{1,40}$")) | ": " + .' "$ao" 2> /dev/null)"; rm -f "$ao"; return $(( cut ? 3 : 1 ))
}
if [[ ${1:-} == --release ]]; then
  [[ ${2:-} =~ ^[1-9][0-9]*$ ]] || die "usage: site_batch.sh --release <receipt number>"
  ans=$(queue_api "$(jq -nc --argjson s "$2" '{action: "release", seq: $s}')") || die "the site refused or failed the release"
  log "receipt $2: released from quarantine: $(jq -c '.released' <<< "$ans") $(jq -r '.note // ""' <<< "$ans")"
  exit 0
fi
# (SITE_SPLIT=work: no token, no call to the site, no credit, ever: each stops the run; SITE_SPLIT=renew: the claim's
# lease only, then the run ends: tools/site_split.sh)
if [[ $SPLIT == work ]]; then
  token() { split_forbidden "an OIDC token was asked for"; }
  queue_api() { split_forbidden "the site's queue was about to be called"; }
fi
if [[ $SPLIT == renew ]]; then split_renew; exit $?; fi
if [[ $SPLIT == release ]]; then split_release "the claim's landing did not finish: tried again"; exit $?; fi
auth=()
[[ -n ${GH_TOKEN:-} ]] && auth=(-c "http.https://github.com/.extraheader=AUTHORIZATION: basic $(printf 'x-access-token:%s' "$GH_TOKEN" | base64 -w0)")
# --main-sync (tools/batch_pr.sh runs it in the background, never waited for by a claim): one at a time on a checkout
# (a lock in the checkout's git dir: a second one leaves it to the first), and in a git dir of its OWN
# ($WS/.git/oma-main-sync, ms_gitdir below: a bare repository that borrows the checkout's objects, objects/info/
# alternates, and fetches into its own), so nothing it does takes a lock in the checkout: a claim's fetch, its commit
# graph, its refs, never wait on it or fail on a lock it holds or left. Its startup is local and bounded (60 s); main
# fetched into its refs/batch/main-full within SITE_MAIN_SYNC_FETCH_SECONDS (300) and before SITE_DEADLINE.
# Every fetch of the site's index of main (this one, ms_refetch, tools/main_sync.py's blobs) is SYNC_FETCH: no commit
# graph written, no automatic gc or maintenance, no FETCH_HEAD, no configured refspec's refs (--refmap=): it writes
# only the ref it names, and is stopped with TERM first (git then removes its own lock files).
SYNC_FETCH=(-c fetch.writeCommitGraph=false -c gc.auto=0 -c maintenance.auto=false fetch -q --no-tags --no-write-fetch-head --refmap=)
# run_grp <seconds> <kill-after> <command...>: the command in a session (so a process group) of its own, every process it
# starts with it (git's remote helpers: git-remote-https, which a timeout of git alone leaves running; timeout(1) also
# stops only its own child once that child ends on TERM); at <seconds> TERM goes to the WHOLE group, and KILL <kill-after>
# s later; a process of the group still there once the command ends (on TERM, or a helper it left) is stopped the same
# way, TERM then KILL within <kill-after> s. Returns the command's status, 124 when its time ran out (as timeout(1)).
# Its stdin is the caller's; never the lock of --main-sync (fd 9: closed for every process it starts, so no helper left
# behind can hold it). It runs in a subshell of its own that, stopped itself (TERM, INT, HUP: ms_bounded's kill_bounded,
# purge_bounded's), first stops its groups (TERM, KILL 1 s later) and only then exits: a group whose leader already
# ended on TERM, its helper ignoring TERM, is never left behind by a stopped caller. (A background child of this shell,
# with no job control, is never a group leader: setsid makes the session without forking, so $! is the session's and
# the group's id.)
grp_stop() {   # <pgid> <grace s>: TERM to the group, up to <grace> s for it to be gone, then KILL
  local i; kill -0 -- "-$1" 2> /dev/null || return 0
  kill -TERM -- "-$1" 2> /dev/null
  for (( i = 0; i < $2 * 10; i++ )); do kill -0 -- "-$1" 2> /dev/null || return 0; command sleep 0.1; done
  kill -KILL -- "-$1" 2> /dev/null; return 0
}
run_grp() {
  (
  s=$1; k=$2; pid=""; w=""; t0=$EPOCHSECONDS; shift 2
  (( s >= 1 )) || exit 124
  trap 'trap "" TERM INT HUP; [[ -z $w ]] || kill -KILL -- "-$w" "$w" 2> /dev/null; [[ -z $pid ]] || grp_stop "$pid" 1; exit 143' TERM INT HUP
  setsid "$@" <&0 9>&- & pid=$!
  setsid bash -c 'command sleep "$1"; kill -TERM -- "-$2"; command sleep "$3"; kill -KILL -- "-$2"' _ "$s" "$pid" "$k" < /dev/null > /dev/null 2>&1 9>&- & w=$!
  wait "$pid" 2> /dev/null; rc=$?
  kill -KILL -- "-$w" "$w" 2> /dev/null; wait "$w" 2> /dev/null   # (its pid too: it may not have made its session yet)
  grp_stop "$pid" "$k"
  (( rc != 0 && EPOCHSECONDS - t0 >= s )) && rc=124
  exit $rc
  )
}
# kill_bounded <grace s> <pid>: <pid>, every process under it, and every process group one of them leads or is in (but
# this shell's own; a group whose leader is gone too: run_grp's, its helper left in it), stopped: TERM to all, then up to
# <grace> s, rescanning, until none of them (processes and groups) is left, then KILL to all. For ms_bounded and
# purge_bounded at their deadlines.
kill_bounded() {
  local g=$1 own P=" $2 " Gs=" " T=" " out live k x
  # (this shell's own group, never stopped: when it cannot be read, no group is, only the processes themselves)
  own=$(ps -o pgid= -p "$BASHPID" 2> /dev/null | tr -d ' '); [[ $own =~ ^[0-9]+$ ]] || own=-1
  for (( k = 0; k <= g * 10; k++ )); do
    # (one ps a scan: the tree under the pids seen so far, their groups, and how many processes of either still run)
    out=$(ps -eo pid=,ppid=,pgid=,stat= 2> /dev/null | awk -v P="$P" -v G="$Gs" -v own="$own" '
      { pid[NR] = $1; pp[NR] = $2; pg[NR] = $3; z[NR] = ($4 ~ /^Z/) }
      END {
        n = split(P, a, " "); for (i = 1; i <= n; i++) inP[a[i]] = 1
        n = split(G, a, " "); for (i = 1; i <= n; i++) inG[a[i]] = 1
        do { ch = 0; for (i = 1; i <= NR; i++) if (!(pid[i] in inP) && (pp[i] in inP) && !z[i]) { inP[pid[i]] = 1; ch = 1 } } while (ch)
        if (own != -1) for (i = 1; i <= NR; i++) if (pg[i] != own && ((pid[i] in inP) || (pg[i] in inP))) inG[pg[i]] = 1
        live = 0; for (i = 1; i <= NR; i++) if (!z[i] && ((pid[i] in inP) || (pg[i] in inG))) live++
        s = " "; for (x in inP) s = s x " "; print s; s = " "; for (x in inG) s = s x " "; print s; print live }')
    P=$(sed -n 1p <<< "$out"); Gs=$(sed -n 2p <<< "$out"); live=$(sed -n 3p <<< "$out")
    [[ ${live:-1} == 0 ]] && return 0
    # (TERM once to each, as it is found: a process that handles TERM is not interrupted again while it stops its own)
    for x in $P; do [[ $T == *" $x "* ]] || { kill -TERM "$x" 2> /dev/null; T+="$x "; }; done
    for x in $Gs; do [[ $T == *" -$x "* ]] || { kill -TERM -- "-$x" 2> /dev/null; T+="-$x "; }; done
    (( k < g * 10 )) && command sleep 0.1
  done
  kill -KILL $P 2> /dev/null; for x in $Gs; do kill -KILL -- "-$x" 2> /dev/null; done
  return 0
}
# ms_gitdir <checkout's git dir> <dir> <end>: <dir> set up (made once, then its settings and the checkout's alternates and
# shallow boundary written again every run), every git call ended by <end>. The lock files left in it, by a run of this
# worker stopped (KILL) while it held them, are removed: only this worker uses <dir>, and only under its lock. Past 200
# packs (one a run, and one a blob batch), it is made again (its caches kept).
ms_gitdir() {
  local w=$1 d=$2 end=$3 obj url v k
  ms_t() { local s=$(( end - $(date +%s) )); (( s >= 1 )) || return 124; run_grp "$s" 2 "$@"; }
  obj=$(ms_t git --git-dir="$w" rev-parse --git-path objects) || return 1
  [[ $obj == /* ]] || obj="$w/$obj"
  url=$(ms_t git --git-dir="$w" config --get remote.origin.url) || return 1
  if [[ -d $d ]] && (( $(find "$d/objects/pack" -maxdepth 1 -name '*.pack' 2>/dev/null | wc -l) > 200 )); then
    rm -rf "$d.old" && mv "$d" "$d.old" || return 1
  fi
  if [[ ! -f $d/HEAD ]]; then
    rm -rf "$d.new" && ms_t git init -q --bare "$d.new" && mv "$d.new" "$d" || return 1
    if [[ -d $d.old ]]; then
      for k in "$d.old"/oma-added "$d.old"/oma-normlen.*.tsv "$d.old"/oma-purge-last; do [[ -e $k ]] && mv "$k" "$d/"; done
    fi
  fi
  rm -rf "$d.old"
  find "$d" \( -name '*.lock' -o -name 'tmp_pack_*' -o -name 'tmp_idx_*' \) -type f -delete 2>/dev/null
  printf '%s\n' "$obj" > "$d/objects/info/alternates" || return 1
  for k in "core.repositoryformatversion 1" "gc.auto 0" "maintenance.auto false" "fetch.writeCommitGraph false" \
           "remote.origin.url $url"; do
    ms_t git --git-dir="$d" config ${k%% *} "${k#* }" || return 1
  done
  # (config --get: 1 is "not set"; any other failure, a timeout too, is no setup: never taken for "not a partial clone")
  v=$(ms_t git --git-dir="$w" config --get remote.origin.promisor); k=$?
  (( k == 0 || k == 1 )) || return 1
  if [[ $k == 0 && $v == true ]]; then   # (a partial clone: so is this)
    v=$(ms_t git --git-dir="$w" config --get remote.origin.partialclonefilter); k=$?
    (( k == 0 || k == 1 )) || return 1; (( k == 0 )) || v=blob:none
    ms_t git --git-dir="$d" config remote.origin.promisor true && ms_t git --git-dir="$d" config extensions.partialclone origin &&
      ms_t git --git-dir="$d" config remote.origin.partialclonefilter "$v" || return 1
  else
    ms_t git --git-dir="$d" config --unset-all remote.origin.promisor; ms_t git --git-dir="$d" config --unset-all extensions.partialclone
  fi
  # (a ref of its own whose commit is gone, say pruned from the checkout's objects it borrowed: deleted, never a fetch
  # or a walk failing on it run after run)
  for k in refs/batch/main-full refs/batch/main-full-sync refs/batch/main-purge; do
    GIT_NO_LAZY_FETCH=1 ms_t git --git-dir="$d" rev-parse -q --verify "$k" > /dev/null 2>&1 || continue
    GIT_NO_LAZY_FETCH=1 ms_t git --git-dir="$d" cat-file -e "$k^{commit}" 2> /dev/null || ms_t git --git-dir="$d" update-ref -d "$k" 2> /dev/null
  done
  # (the checkout's shallow boundary is this dir's too: it reads the checkout's history; none, none. Where git keeps it:
  # --git-path, as for objects)
  k=$(ms_t git --git-dir="$w" rev-parse --git-path shallow) || return 1
  [[ $k == /* ]] || k="$w/$k"
  if [[ -f $k ]]; then cp "$k" "$d/shallow.new" && mv -f "$d/shallow.new" "$d/shallow" || return 1
  else rm -f "$d/shallow"; fi
}
MAIN_REF=refs/batch/main; fetch_t=(); GD=$WS
if [[ ${1:-} == --main-sync ]]; then
  [[ ${SITE_MAIN_SYNC:-1} != 0 ]] || exit 0
  MAIN_REF=refs/batch/main-full
  wsg=$("${G[@]}" rev-parse --absolute-git-dir 2>/dev/null) || die "main index: no git dir"
  exec 9> "$wsg/oma-main-sync.flock" || die "main index: cannot open its lock"
  flock -n 9 || { log "main index: another --main-sync runs on this checkout: left to it"; exit 0; }
  ms_gitdir "$wsg" "$wsg/oma-main-sync" $(( $(date +%s) + 60 )) || die "main index: its own git dir could not be set up"
  GD="$wsg/oma-main-sync"; G=(git -C "$GD")
  t=${SITE_MAIN_SYNC_FETCH_SECONDS:-300}; [[ $t =~ ^[1-9][0-9]*$ ]] || t=300
  d=${SITE_DEADLINE:-0}; [[ $d =~ ^[0-9]+$ ]] || d=0; d=$(( 10#$d ))
  (( d == 0 || d - $(date +%s) - 5 >= t )) || t=$(( d - $(date +%s) - 5 ))
  (( t >= 1 )) || { log "main index: no time for a sync before the deadline"; exit 0; }
  fetch_t=(run_grp "$t" 5)
  MAIN_OBSERVED=$(date -u +%s)
  "${fetch_t[@]}" "${G[@]}" "${SYNC_FETCH[@]}" origin "+refs/heads/main:$MAIN_REF" || die "cannot fetch main"
else
  MAIN_OBSERVED=$(date -u +%s)   # (main is at least as new as this once fetched: the index's observedAt, lib/mainindex.ts)
  "${G[@]}" fetch -q --no-tags origin "+refs/heads/main:$MAIN_REF" || die "cannot fetch main"
fi

# --- the first addition of each statement and reduction on main ------------------------------------------------------
# added_index [<commit> [<end>]]: prints the path of the index of <commit> (default START, the claim's main) ("<path>\t
# <commit>\t<epoch>", the first addition of each statements/ and reductions/ file), kept in the git dir
# (<git dir>/oma-added/<commit>) for later runs on the same runner: one of them scans only the first-parent commits
# since a kept index whose commit is on <commit>'s first-parent chain (main's earlier tips are). The same index, for the
# claim's filed-early check (reached_main, below) and for the site's index of main (its addedAt, main_sync below).
# Its first line says whether the history it was read from is whole: "#oma-added complete" (not a shallow clone: main's
# whole first-parent history read, and any kept index it extends complete too), or "#oma-added partial <id of the
# shallow boundary>" (a shallow clone: a path added, removed and added again may have its first addition cut off; the
# site's index never takes an addedAt from it). A kept index is reused or extended only when its line is what the
# history now gives (the same boundary, or complete): one read from a history since deepened or unshallowed is built
# again. Fails when it cannot be built (then, without <end>, $BC/added.failed: not tried again in this run); with <end>
# (epoch seconds) every git call ends by then (failing: not marked, a claim may still build it).
added_index() {
  local at=${1:-${START:-}} end=${2:-} gd dir out base k tmp hdr sh ch="$BC/added.chain.$BASHPID"   # (a file of this call's own)
  [[ $at =~ ^[0-9a-f]{40}$ ]] || return 1
  if [[ -z $end ]] && [[ -e $BC/added.failed ]]; then return 1; fi
  ai_t() {   # (every git call within <end>, each given the time then left)
    local s; [[ -n $end ]] || { "$@"; return; }
    s=$(( end - $(date +%s) )); (( s >= 2 )) || return 124; run_grp "$s" 2 "$@"
  }
  ai_fail() { rm -f "$ch" ${tmp:+"$tmp"}; [[ -n $end ]] || : > "$BC/added.failed"; return 1; }
  gd=$(ai_t "${G[@]}" rev-parse --absolute-git-dir 2>/dev/null) && sh=$(ai_t "${G[@]}" rev-parse --is-shallow-repository 2>/dev/null) || { ai_fail; return 1; }
  case $sh in
    false) hdr="#oma-added complete" ;;
    true) k=$(ai_t "${G[@]}" rev-parse --path-format=absolute --git-path shallow 2>/dev/null) &&
          k=$(sha1sum < "$k" 2>/dev/null | cut -c1-40) && [[ $k =~ ^[0-9a-f]{40}$ ]] || { ai_fail; return 1; }
          hdr="#oma-added partial $k" ;;
    *) ai_fail; return 1 ;;
  esac
  dir="$gd/oma-added"; out="$dir/$at"
  [[ -s $out && $(head -n 1 "$out" 2>/dev/null) == "$hdr" ]] && { printf '%s\n' "$out"; return 0; }
  mkdir -p "$dir" && ai_t "${G[@]}" rev-list --first-parent "$at" > "$ch" 2>/dev/null || { ai_fail; return 1; }
  base=""
  for k in $(ls -t "$dir" 2>/dev/null | grep -xE '[0-9a-f]{40}' | head -20); do
    [[ $k != "$at" ]] && grep -qxF "$k" "$ch" && [[ -s $dir/$k && $(head -n 1 "$dir/$k" 2>/dev/null) == "$hdr" ]] && { base=$k; break; }
  done
  rm -f "$ch"
  tmp=$(mktemp "$dir/.scan.XXXXXX") || { ai_fail; return 1; }
  # newest first, then the kept index (older): the last line for a path is its oldest addition
  if { printf '%s\n' "$hdr" &&
       { ai_t "${G[@]}" log --first-parent --no-renames --diff-filter=A --name-only --format='@%H %ct' "$at" ${base:+"^$base"} -- statements reductions |
           awk '/^@/ { c = substr($1, 2); t = $2; next } NF { print $0 "\t" c "\t" t }' &&
         { [[ -z $base ]] || cat "$dir/$base"; }; } | awk -F'\t' 'NF == 3 { l[$1] = $0 } END { for (p in l) print l[p] }'; } > "$tmp" &&
     (( $(wc -l < "$tmp") > 1 )) && mv -f "$tmp" "$out"; then
    ls -t "$dir" | grep -xE '[0-9a-f]{40}' | tail -n +6 | while read -r k; do rm -f "${dir:?}/${k:?}"; done   # the 5 newest kept
    printf '%s\n' "$out"; return 0
  fi
  ai_fail; return 1
}

# --- the site's index of main (lib/mainindex.ts) ----------------------------------------------------------------------
# After the fetch of main, the site's index is brought to it (tools/main_sync.py: what changed since the commit the site
# records, from the trees), so the site can refuse at its door the files main has already (already on main, a proof not
# shorter) and purge them from the queue. Never in the way of a claim, and FAIL OPEN: a failure is logged, and the site,
# with no fresh index, refuses nothing by it.
#   - a claim run (before its claim): a delta or a confirmation only, the whole of it (the record read, the token, the
#     plan, every call and retry) in its own processes, stopped at the end of SITE_MAIN_SYNC_SECONDS (60) whatever it
#     is doing (ms_bounded), and only when that and a claim's checks still fit before SITE_DEADLINE (checked again
#     after it). A delta of more than 5 calls, or one whose calls no longer fit (8 s each), is left to --main-sync.
#   - --main-sync (tools/batch_pr.sh, in the background, never a claim): a full load too, when the site records no
#     index, one left half-written (MAIN_SYNC_STALE minutes, 15), or one the job cannot build on, within
#     SITE_MAIN_SYNC_FULL_SECONDS (1500) and before SITE_DEADLINE, stopped at its end the same way; never begun with less
#     than SITE_MAIN_SYNC_FULL_MIN (300) s, nor its first call sent without 3 s a call and 30 more left.
# The record is read through the authenticated main_state action, after the fetch: unreadable is "nothing sent", never
# "no index". The site's commit R and main's C: R = C, a confirmation; R on C's first-parent chain, a delta from R; R
# an ancestor of C otherwise, a full load to C; neither the other's ancestor (main rewritten, in a full clone): main
# fetched again (bounded) and the relation read again before any full load replaces R (R may be the newer main another
# shard synced); C an ancestor of R (the site's is newer): main rolled back, or an older fetch (below). R not in the clone: main fetched again and looked
# at again; still not there, a full load only if the site's index is stale anyway (MAIN_INDEX_MAX_AGE minutes, 30; an
# unreadable age: left alone). Main is fetched again (ms_refetch) only by --main-sync, in its own git dir, and once in
# EVERY round that finds R diverged or absent, or a stale sync to take over: a round after a base_mismatch judges the
# record it read then against a fetch of that round, never an earlier one (another shard may have rewritten and
# published main meanwhile); a fetch that fails or has no time left replaces nothing. Any relation that cannot be read (a git error, a timeout: no lazy fetch is ever
# made, GIT_NO_LAZY_FETCH) is nothing sent: never a full load to an older commit. A full load is sent with the record
# it replaces (expect): the site refuses it if the record moved meanwhile. Another job's sync in progress (pending, its
# last chunk within MAIN_SYNC_STALE minutes): left to it; a stale one is taken over only by --main-sync, after main is
# fetched again and found not older than it, and bound to that very sync (its id and last chunk, expectSync). A first
# chunk refused (base_mismatch: another job synced) reads the record again, up to 3 times. Every chunk carries the
# sync's id and its number: sent again after a lost answer, the site answers "ok" without applying it twice.
# Observations of main (when this job fetched it, whole seconds) are strictly ordered: nothing that changes the site's
# commit is planned or sent from a fetch that is not after the record's observation (ms_after: a later second, or the
# same second of the same commit; two fetches of different commits in one second are unordered): --main-sync fetches
# main again first, in a later second (R on main as fetched but not observed before: main may have been reset to an
# ancestor and that published), a claim run leaves it; the site refuses such a sync too, in the same transaction as its
# write. The site's commit newer than main (main an ancestor of it): --main-sync fetches main again, and when that
# observation, after the record's, still finds main below it (main rolled back), the index is invalidated (main_invalidate:
# that generation only, guarded by its commit, gen and the observation) and the older tip loaded in full; a claim run
# whose fetch is after the record's invalidates it alone (the load left to --main-sync). Every bounded git call and
# main_sync.py (and each of its blob fetches) runs in a process group of its own (run_grp), stopped whole at its time,
# and whole when run_grp itself is stopped: no remote helper outlives it, and none holds --main-sync's lock (fd 9).
# addedAt: from added_index of C (the claim's own filed-early index, built or extended within the time) when it is
# complete (main's whole first-parent history read: not a shallow clone); none in time, or a shallow clone's: addedAt
# null, unknown, which the site never decides on. The proofs the site lists with an unknown normLen
# (main_state unknownLens) are read again in a delta (a bounded backfill). SITE_MAIN_SYNC=0: no sync.
MS_DIR="$BC/main_sync"; ms_end=0
ms_secs() { local s=$(( ms_end - $(date +%s) )); (( s > ${1:-60} )) && s=${1:-60}; (( s >= 2 )) && echo "$s"; }   # a step's time
mgit() { local s; s=$(ms_secs 60) || return 124; GIT_NO_LAZY_FETCH=1 run_grp "$s" 2 "${G[@]}" "$@"; }
main_api() {  # $1: a file holding the body (no token); prints the answer; tried until answered (HTTP 200) or ms_end
  local f=$1 t s code="" ao="$MS_DIR/api.out" oidc
  for t in 1 2 3; do
    s=$(ms_secs 60) && (( s >= 5 )) || break
    # (the token first, in the time left: never a call sent without one)
    if oidc=$(token $(( s > 30 ? 30 : s - 2 ))) && [[ -n $oidc ]] && s=$(ms_secs 60) && (( s >= 3 )); then
      code=$(OIDC="$oidc" jq -c '. + {oidc: env.OIDC}' "$f" |
        curl -sS -m "$s" -o "$ao" -w '%{http_code}' -H 'Content-Type: application/json' --data-binary @- "$SITE/api/queue" 2>/dev/null) || code=000
      [[ $code == 200 ]] && { cat "$ao"; rm -f "$ao"; return 0; }
      [[ $code == 4[0-9][0-9] ]] && break   # (refused: the same body again changes nothing)
    else code="no token"; fi
    (( t < 3 )) && s=$(ms_secs 60) && (( s >= 2 * t + 5 )) || break
    sleep $(( 2 * t ))
  done
  log "main index: the site answered HTTP ${code:-nothing}: $(head -c 200 "$ao" 2>/dev/null)"; rm -f "$ao"; return 1
}
# main_relation <R> <C>: same | fp (R on C's first-parent chain) | ancestor (R an ancestor of C, not on that chain) |
# newer (C an ancestor of R) | diverged (neither, in a full clone) | absent (R not in the clone) | unknown
main_relation() {
  local R=$1 C=$2 rc x x1
  [[ $R == "$C" ]] && { echo same; return; }
  mgit cat-file -e "$R^{commit}" 2> /dev/null; rc=$?
  (( rc == 0 )) || { (( rc == 128 || rc == 1 )) && echo absent || echo unknown; return; }
  mgit merge-base --is-ancestor "$R" "$C" 2> /dev/null; rc=$?
  if (( rc == 0 )); then
    # (the oldest commit of R..C on C's first-parent chain has R for its first parent; a root there, R is not on it)
    x=$(mgit rev-list --first-parent "$R..$C" 2> /dev/null | tail -n 1) && [[ $x =~ ^[0-9a-f]{40}$ ]] || { echo unknown; return; }
    if x1=$(mgit rev-parse --verify -q "$x^1" 2> /dev/null); then [[ $x1 == "$R" ]] && echo fp || echo ancestor
    elif [[ $(mgit rev-list --parents -n 1 "$x" 2> /dev/null) == "$x" ]]; then echo ancestor
    else echo unknown; fi
  elif (( rc == 1 )); then
    mgit merge-base --is-ancestor "$C" "$R" 2> /dev/null; rc=$?
    if (( rc == 0 )); then echo newer
    elif (( rc == 1 )) && [[ $("${G[@]}" rev-parse --is-shallow-repository 2> /dev/null) == false ]]; then echo diverged
    else echo unknown; fi   # (a shallow clone cannot prove that neither is the other's ancestor)
  else echo unknown; fi
}
# main fetched again (bounded, SYNC_FETCH) into its own ref: C and obs (main_sync's) are then that fetch's. --main-sync
# only (its own git dir): a claim run's sync never fetches (it writes nothing in the checkout's git dir but its caches).
# Its observation is in a second after the record's (OBS), so ordered after it (ms_after): it waits for that second
# when the record's is this one or the one before (never longer: a record further ahead, a clock gone back, is not
# waited for).
ms_refetch() {
  local s t; fetched=1
  [[ $mode == full ]] || return 1
  if [[ -n $OBS ]] && t=$(date -u -d "$OBS" +%s 2> /dev/null) && (( t >= $(date -u +%s) && t <= $(date -u +%s) + 1 )); then
    while (( $(date -u +%s) <= t )); do command sleep 0.1; done
  fi
  s=$(date -u +%s)
  mgit "${SYNC_FETCH[@]}" origin "+refs/heads/main:$MAIN_REF-sync" 2> /dev/null && C=$("${G[@]}" rev-parse --verify -q "$MAIN_REF-sync") || return 1
  obs=$s
}
# ms_after <the record's observedAt> <its observedCommit>: 0 when this job's observation of main (obs, of C) is after
# the record's (none recorded: 0): in a later second, or in the same second and of the same commit; 1 otherwise, or when
# the record's cannot be read (which is newer not known). Two observations of different commits in the same second are
# unordered: neither is after the other. The site refuses a sync that would change its commit from an observation not
# after its own anyway (lib/mainindex.ts mainSync, the same rule in the same seconds); this is the job's side of it, so
# it neither plans nor sends one: a job whose fetch is not after the record's never knows whether main moved on or back
# since (an ancestor rollback that another job published looks like an older commit).
ms_after() {
  local t
  [[ -n $1 ]] || return 0
  t=$(date -u -d "$1" +%s 2> /dev/null) && [[ $t =~ ^[0-9]+$ ]] || return 1
  (( obs > t )) || { (( obs == t )) && [[ -n $2 && $2 == "$C" ]]; }
}
# ms_invalidate: the index the record holds (R, its generation GEN) made unusable on the site (main_invalidate): main
# as observed now (C, obs) is an ancestor of it, observed after the record's (main rolled back below the published
# commit). Guarded by that generation and the observation: anything else meanwhile, and nothing is written. 0: done.
ms_invalidate() {
  local ans
  jq -nc --arg r "$R" --argjson g "$GEN" --arg c "$C" --arg o "$(date -u -d "@$obs" +%Y-%m-%dT%H:%M:%SZ)" \
    '{action: "main_invalidate", commit: $r, gen: $g, main: $c, observedAt: $o}' > "$MS_DIR/invalidate.json" || return 1
  ans=$(main_api "$MS_DIR/invalidate.json") && [[ $(jq -r '.result // ""' <<< "$ans" 2> /dev/null) == ok ]] ||
    { log "main index: the site's ${R:0:12} could not be invalidated: $(jq -r '.result // ""' <<< "$ans" 2> /dev/null)"; return 1; }
  log "main index: main (${C:0:12}) is an ancestor of the site's ${R:0:12}, observed after it (main rolled back): the index invalidated"
}
main_sync() {  # $1: delta (a claim run: never a full load) | full (--main-sync)
  local mode=$1 round st R P PA OBS OC GEN SID SSEQ pa C obs rel base expect esync eseq n k ans res sid s fetched=0 f full_min idx bf m
  full_min=${SITE_MAIN_SYNC_FULL_MIN:-300}; [[ $full_min =~ ^[0-9]+$ ]] || full_min=300; full_min=$(( 10#$full_min ))
  rm -rf "${MS_DIR:?}"; mkdir -p "$MS_DIR" || return 1
  C=$("${G[@]}" rev-parse --verify -q "$MAIN_REF") || return 1; obs=$MAIN_OBSERVED
  printf '{"action":"main_state"}' > "$MS_DIR/state.json"
  for round in 1 2 3; do
    # (each round reads the record again, and a state it finds diverged, or a stale sync to take over, is judged against
    # a fetch of main made in that round: a fetch from an earlier round may be older than what another shard published
    # meanwhile, and no time for a fresh one is no replacement)
    fetched=0
    st=$(main_api "$MS_DIR/state.json") && jq -e '.ok == true and (.state | type == "object")' <<< "$st" > /dev/null 2>&1 ||
      { log "main index: the site's record could not be read: nothing sent"; return 1; }
    R=$(jq -r '.state.commit // ""' <<< "$st"); P=$(jq -r '.state.pending // ""' <<< "$st")
    PA=$(jq -r '.state.pendingAt // ""' <<< "$st"); OBS=$(jq -r '.state.observedAt // ""' <<< "$st")
    OC=$(jq -r '.state.observedCommit // ""' <<< "$st"); GEN=$(jq -r '.state.gen // 0' <<< "$st")
    SID=$(jq -r '.state.syncId // ""' <<< "$st"); SSEQ=$(jq -r '.state.seq // 0' <<< "$st")
    [[ ( -z $R || $R =~ ^[0-9a-f]{40}$ ) && ( -z $P || $P =~ ^[0-9a-f]{40}$ ) && $GEN =~ ^[0-9]{1,15}$ ]] ||
      { log "main index: the site's record is not readable: nothing sent"; return 1; }
    bf="$MS_DIR/backfill.tsv"
    # (a claim run reads back at most 100 of them: its sync is short, and the delta's own come first anyway)
    jq -r --argjson m "$([[ $mode == full ]] && echo 500 || echo 100)" '.state.unknownLens // [] | .[:$m] | .[] | select((.path | type == "string") and (.blob | type == "string")) | "\(.path)\t\(.blob)"' <<< "$st" > "$bf" 2> /dev/null || : > "$bf"
    base=""; expect=-; esync=-; eseq=-
    if [[ -n $P ]]; then
      [[ -n $PA ]] && pa=$(date -u -d "$PA" +%s 2> /dev/null) ||
        { log "main index: a sync to ${P:0:12} in progress, of unreadable age: left alone"; return 0; }
      if (( $(date +%s) - pa < ${MAIN_SYNC_STALE:-15} * 60 )); then
        log "main index: another job's sync to ${P:0:12} is in progress"; return 0
      fi
      [[ $SID =~ ^[A-Za-z0-9_-]{8,64}$ && $SSEQ =~ ^[1-9][0-9]{0,8}$ ]] ||
        { log "main index: a sync to ${P:0:12} left half-written, not identified: left alone"; return 0; }
      [[ $mode == full ]] || { log "main index: a sync to ${P:0:12} left half-written: left to the next --main-sync run"; return 0; }
      # (taken over only for a main at least as new as the one it was going to: fetched again, and looked at)
      (( fetched )) || ms_refetch || { log "main index: main could not be fetched again: the stale sync left alone"; return 1; }
      rel=$(main_relation "$P" "$C")
      ms_after "$OBS" "$OC" || { log "main index: the record was observed on main after this fetch: the stale sync left alone"; return 0; }
      case $rel in
        same|fp|ancestor|diverged|absent) ;;
        newer) log "main index: the stale sync's ${P:0:12} is newer than main as fetched: left alone"; return 0 ;;
        *) log "main index: how the stale sync's ${P:0:12} and main's ${C:0:12} relate could not be read: nothing sent"; return 1 ;;
      esac
      base=-; expect=${R:--}; esync=$SID; eseq=$SSEQ   # (the site lets only that very sync, still stale, be taken over)
    elif [[ -z $R ]]; then
      # (no index: none yet, or one invalidated; a load only from an observation after the record's, if it holds one)
      if ! ms_after "$OBS" "$OC"; then
        [[ $mode == full ]] && (( ! fetched )) && ms_refetch && ms_after "$OBS" "$OC" ||
          { log "main index: no index, and the site's record was observed on main after this fetch: left alone"; return 0; }
      fi
      base=-
    else
      rel=$(main_relation "$R" "$C")
      if [[ $mode == full ]] && (( ! fetched )) &&
         { [[ $rel == absent || $rel == diverged || $rel == newer ]] || { [[ $rel == fp || $rel == ancestor ]] && ! ms_after "$OBS" "$OC"; }; }; then
        # the site's commit is not in the clone (a newer main than this fetch?), or not on main as fetched (another
        # shard's newer main, after a rewrite?), or newer than main as fetched (main rolled back below it, or only an
        # older fetch?), or on it but not observed before this fetch (main reset to an ancestor and that published by
        # another shard?): main fetched again, once, in a second after the record's, and looked at again before
        # anything replaces it
        if ms_refetch; then rel=$(main_relation "$R" "$C"); else rel=unknown; fi
      fi
      # (a sync that changes the commit only from an observation of main after the record's: otherwise, which is newer
      # is not known, and nothing is sent; --main-sync has fetched again above, a claim run fetches nothing)
      if [[ $rel != same && $rel != unknown ]] && ! ms_after "$OBS" "$OC"; then
        if [[ $rel == newer ]]; then log "main index: the site's (${R:0:12}) is newer than this fetch"; return 0; fi
        log "main index: the site's ${R:0:12} was observed on main after this fetch of ${C:0:12}: left alone"; return 0
      fi
      case $rel in
        same|fp) base=$R ;;
        ancestor|diverged) base=-; expect=$R ;;
        newer)
          # main, observed after the record, is an ancestor of the site's commit: main was rolled back below it. That
          # index describes a main that is no more: invalidated at once (that generation only), then the older tip
          # loaded in full (--main-sync: the record is read again, with no index now); a claim run, which never loads
          # in full, leaves the load to --main-sync
          ms_invalidate || return 1
          [[ $mode == full ]] || { log "main index: a full load is needed: left to the next --main-sync run"; return 0; }
          continue ;;
        absent)
          if [[ -n $OBS ]]; then
            s=$(date -u -d "$OBS" +%s 2> /dev/null) || { log "main index: the site's commit ${R:0:12} is not on main as fetched, of unreadable age: left alone"; return 0; }
            if (( $(date +%s) - s < ${MAIN_INDEX_MAX_AGE:-30} * 60 )); then
              log "main index: the site's commit ${R:0:12} is not on main as fetched, and recent: left alone"; return 0
            fi
          fi
          base=-; expect=$R ;;
        *) log "main index: how the site's ${R:0:12} and main's ${C:0:12} relate could not be read: nothing sent"; return 1 ;;
      esac
    fi
    if [[ $base == - ]]; then
      [[ $mode == full ]] || { log "main index: a full load is needed: left to the next --main-sync run"; return 0; }
      (( ms_end - $(date +%s) >= full_min )) || { log "main index: a full load is needed, and no time for one in this run"; return 0; }
    fi
    # the first additions (addedAt): the job's own index of C, built or extended in the time it may take (a full load:
    # half of it; a delta: all but 25 s, and only when statements or reductions changed); none: addedAt unknown (null)
    idx=""; s=$(( ms_end - $(date +%s) ))
    if [[ $base == - ]] || [[ -n $(mgit diff-tree -r --name-only --no-renames "$base" "$C" -- statements reductions 2> /dev/null | head -n 1) ]]; then
      if [[ $base == - ]]; then s=$(( s / 2 )); else s=$(( s - 25 )); fi
      idx=$(added_index "$C" $(( $(date +%s) + s ))) || { idx=""; log "main index: no first-addition index of ${C:0:12} in time: addedAt sent as unknown"; }
    fi
    sid="m$(date -u +%Y%m%d%H%M%S)$RANDOM$RANDOM"
    s=$(ms_secs 100000) || { log "main index: out of time"; return 1; }
    rm -rf "${MS_DIR:?}/chunks"
    # (the blobs' fetches stop halfway for a full load, 25 s before the end for a delta: the calls have the rest)
    f=$(( s - 25 )); (( f < 0 )) && f=0; [[ $base == - ]] && f=$(( s / 2 ))
    n=$(MAIN_SYNC_DEADLINE=$(( $(date +%s) + f )) MAIN_SYNC_ADDED_INDEX="$idx" MAIN_SYNC_BACKFILL="$bf" run_grp "$s" 3 \
        python3 -I "$ROOT/tools/main_sync.py" "${GD:-$WS}" "$C" "$base" "$MS_DIR/chunks" "$sid" "$(date -u -d "@$obs" +%Y-%m-%dT%H:%M:%SZ)" "$expect" "$esync" "$eseq") ||
      { log "main index: the sync could not be planned in time"; return 1; }
    [[ $n =~ ^[1-9][0-9]{0,5}$ && $(find "$MS_DIR/chunks" -maxdepth 1 -name '*.json' | wc -l) == "$n" ]] ||
      { log "main index: the plan is not readable: nothing sent"; return 1; }
    # (calls begun only when they can all end in time: a sync cut short leaves the site's index pending, unusable,
    # until it is stale and taken over by a full load)
    s=$(( ms_end - $(date +%s) ))
    if [[ $base == - ]]; then
      (( s >= n * 3 + 30 )) || { log "main index: no time left to send a full load of $n calls: nothing sent"; return 0; }
    elif (( n > 1 )); then
      m=${MS_MAX_CALLS:-5}; [[ $m =~ ^[1-9]$ ]] || m=5
      if [[ $mode == delta ]] && (( n > m )); then log "main index: a delta of $n calls: left to the next --main-sync run"; return 0; fi
      (( s >= n * 8 + 10 )) || { log "main index: no time left to send $n calls: nothing sent"; return 0; }
    fi
    for (( k = 1; k <= n; k++ )); do
      f="$MS_DIR/chunks/$(printf '%04d' "$k").json"
      ans=$(main_api "$f") || { log "main index: chunk $k of $n not answered: the sync stops there (taken over once stale)"; return 1; }
      res=$(jq -r '.result // ""' <<< "$ans" 2> /dev/null)
      [[ $res == ok ]] && continue
      if [[ $res == base_mismatch && $k == 1 ]]; then log "main index: the site's record moved: read again"; continue 2; fi
      log "main index: chunk $k of $n answered ${res:-nothing}"; return 1
    done
    log "main index: ${C:0:12} ($([[ $base == - ]] && echo "full load" || echo "from ${base:0:12}"), $n call(s))"
    return 0
  done
  log "main index: the site's record moved three times meanwhile; next run"; return 1
}
main_sync_run() { local rc; main_sync "$@"; rc=$?; rm -rf "${MS_DIR:?}"; return $rc; }
# ms_bounded <mode> <seconds>: main_sync_run in a process of its own (never holding --main-sync's lock, fd 9), with
# that budget: its own deadline (ms_end) 6 s before the end, so every bounded call of it (run_grp: TERM at ms_end at
# the latest, KILL at most 3 s later) is over 3 s before the end; still running then, it is stopped whatever it is
# doing (kill_bounded: TERM to it, every process under it and their process groups, KILL within 2 s): a slow token, a
# slow site, a retry or a git call that ignores its timeout cannot hold the caller past it
ms_bounded() {
  local mode=$1 b=$2 end pid rc
  end=$(( $(date +%s) + b ))
  ( exec 9>&-; ms_end=$(( end - 6 )); main_sync_run "$mode" ) & pid=$!
  while kill -0 "$pid" 2> /dev/null && (( $(date +%s) < end - 3 )); do command sleep 0.2; done
  if kill -0 "$pid" 2> /dev/null; then
    log "main index: the sync ran out of its ${b} s: stopped"
    kill_bounded 2 "$pid"
  fi
  wait "$pid" 2> /dev/null; rc=$?
  rm -rf "${MS_DIR:?}"; return $rc
}
# --- the queue's purge, confirmed by this job (lib/mainpurge.ts) ------------------------------------------------------
# Queued receipts that can no longer land are rejected before any claim, but never on the site's copy of main alone
# (it may lag main: an upstream revert or a lengthened proof leaves no trace in it until the next sync). In --main-sync
# only (tools/batch_pr.sh runs it in the background, never waited for by a claim: a claim is never delayed by it), after
# the sync, within SITE_PURGE_SECONDS (180) and before SITE_DEADLINE, stopped at its end whatever it is doing; SITE_PURGE=0:
# none. Up to SITE_PURGE_ROUNDS (5) rounds of:
#   - purge_candidates: the site offers at most 200 receipts its copy says cannot land (seq, path, gitBlob, the
#     candidate's normLen for a proof that differs, a reason it guesses), first those at the paths main added or changed
#     since this checkout's last purge (oma-purge-last in --main-sync's own git dir, ${GD}), then those received since
#     the last purge (the files the site's door hinted at among them), then a sweep of the queue;
#   - each judged on main as fetched by THIS job after the first offer (refs/batch/main-purge in --main-sync's own git
#     dir: a SYNC_FETCH of origin's main, as the sync's own, that takes no lock in the checkout and leaves none; never the
#     sync's earlier fetch, which predates the offer), every tree and blob read there ("${G[@]}"), exactly as a claim
#     judges a file before its checks: the path in that tree (a regular file) with the candidate's blob, or a statement or
#     reduction there (already_on_main); a proof there whose length (tools/prooflen.py, of main's blob read here) the
#     candidate's is not shorter than by the shortest-proof rule (prooflen.py's own `shorter`): not_shorter. A path not
#     there, a shorter proof, a blob that cannot be read in time, a length unknown, anything malformed: not confirmed;
#   - purge_confirm: the confirmed ones (commit, when it was fetched), which the site rejects only if still as offered
#     (queued, never claimed, received by then), with the offer's cursors (cursor, tail) once every candidate of it was
#     judged: the site moves them only with the confirmations (and oma-purge-last is written only then), so a round cut
#     short or lost is offered again. A round starts only with 20 s left, a candidate is judged only with 15 s left,
#     and a blob read always leaves 10 s for the round's purge_confirm. Rounds go on until the sweep's cursor is back at
#     0 and the tail is drained (tailDone).
# Any failure (the fetch, a call, the tree) confirms nothing: the receipts stay queued for a claim to decide.
PG_DIR="$BC/purge"
# pg_secs: a blob read's time, at most 30 s, and always 10 s left after it for the round's purge_confirm
pg_secs() { local s=$(( ms_end - $(date +%s) - 10 )); (( s > 30 )) && s=30; (( s >= 2 )) && echo "$s"; }
# pg_len <main's blob> <the candidate's normLen>: "shorter|not_shorter <main's length>" (cached by blob), or fails: 2
# when it ran out of time (no time left for a read, or a read stopped at its time: the proof not judged), 1 otherwise
pg_len() {
  local b=$1 n=$2 f="$PG_DIR/blob.$1" s m rc h
  if [[ ! -f $f.len ]]; then
    # (each in a process group of its own, stopped whole at its time: run_grp, as every bounded git call of the job; its
    # stdin never the list of candidates being read; the time taken again for each call)
    s=$(pg_secs) || return 2
    rc=0; run_grp "$s" 2 "${G[@]}" cat-file blob "$b" > "$f" 2> /dev/null < /dev/null || rc=$?   # (a blob-less clone fetches it)
    (( rc == 124 )) && return 2; (( rc == 0 )) || return 1
    s=$(pg_secs) || return 2
    rc=0; h=$(run_grp "$s" 2 "${G[@]}" hash-object --no-filters -t blob "$f" 2> /dev/null < /dev/null) || rc=$?
    (( rc == 124 )) && return 2; [[ $rc == 0 && $h == "$b" ]] || return 1   # (read whole)
    python3 -I "$ROOT/tools/prooflen.py" "$f" > "$f.len.tmp" 2> /dev/null && mv "$f.len.tmp" "$f.len" || return 1
  fi
  m=$(cat "$f.len"); [[ $m =~ ^[0-9]+$ ]] || return 1
  python3 -I -c 'import runpy, sys
m = runpy.run_path(sys.argv[1])
o, n = int(sys.argv[2]), int(sys.argv[3])
print("shorter" if m["shorter"](o, n) else "not_shorter", o)' "$ROOT/tools/prooflen.py" "$m" "$n" 2> /dev/null
}
purge_run() {
  local C0 lastf last round rounds ans sk n PC="" pobs="" k seq path blob len line mb conf=0 rej res cur whole
  local -a P=()
  local -A on=()
  rm -rf "${PG_DIR:?}"; mkdir -p "$PG_DIR" "$MS_DIR" || return 1
  C0=$("${G[@]}" rev-parse --verify -q "$MAIN_REF") || return 1
  [[ $GD != "$WS" && -d $GD ]] || return 1   # (--main-sync only: its own git dir, never the checkout's)
  lastf="$GD/oma-purge-last"
  last=$(cat "$lastf" 2> /dev/null) || last=""
  : > "$PG_DIR/paths"
  if [[ $last =~ ^[0-9a-f]{40}$ && $last != "$C0" ]]; then
    # (into a file first, then capped by awk, which reads to the end: no SIGPIPE under pipefail empties the list)
    if mgit diff-tree -r --name-only --no-renames --diff-filter=AM "$last" "$C0" -- statements reductions proofs > "$PG_DIR/diff" 2> /dev/null; then
      { grep -E "$SUB_RE" "$PG_DIR/diff" || true; } | awk 'NR <= 500' > "$PG_DIR/paths" || : > "$PG_DIR/paths"
    fi
  fi
  rounds=${SITE_PURGE_ROUNDS:-5}; [[ $rounds =~ ^[1-9][0-9]?$ ]] || rounds=5
  for (( round = 1; round <= rounds; round++ )); do
    (( ms_end - $(date +%s) >= 20 )) || { log "purge: no time for round $round"; break; }
    if (( round == 1 )); then jq -R . "$PG_DIR/paths" | jq -sc '{action: "purge_candidates", paths: .}' > "$PG_DIR/req.json"
    else printf '{"action":"purge_candidates"}' > "$PG_DIR/req.json"; fi
    ans=$(main_api "$PG_DIR/req.json") && jq -e '.ok == true and (.candidates | type == "array")' <<< "$ans" > /dev/null 2>&1 ||
      { log "purge: the site's candidates could not be read: nothing purged"; return 1; }
    sk=$(jq -r '.skipped // ""' <<< "$ans")
    [[ -z $sk ]] || { log "purge: nothing offered ($sk)"; return 0; }
    jq -r '.candidates[] | [(.seq | tostring), (.path | tostring), (.gitBlob | tostring), (if (.normLen | type) == "number" then .normLen | tostring else "-" end)] | @tsv' \
      <<< "$ans" > "$PG_DIR/cands.tsv" 2> /dev/null || { log "purge: the site's candidates are not readable: nothing purged"; return 1; }
    n=$(wc -l < "$PG_DIR/cands.tsv")
    : > "$PG_DIR/confirmed"; whole=1
    if (( n > 0 )); then
      if [[ -z $PC ]]; then
        # main as it is now, fetched after the offer: the tree every candidate is judged on
        pobs=$(date -u +%s)
        mgit "${SYNC_FETCH[@]}" origin "+refs/heads/main:refs/batch/main-purge" 2> /dev/null &&
          PC=$("${G[@]}" rev-parse --verify -q refs/batch/main-purge) && [[ $PC =~ ^[0-9a-f]{40}$ ]] ||
          { log "purge: main could not be fetched: nothing purged"; return 1; }
      fi
      cut -f2 "$PG_DIR/cands.tsv" | grep -E "$SUB_RE" | sort -u > "$PG_DIR/cpaths"
      on=()
      if [[ -s $PG_DIR/cpaths ]]; then
        mapfile -t P < "$PG_DIR/cpaths"
        mgit ls-tree -z "$PC" -- "${P[@]}" > "$PG_DIR/tree" 2> /dev/null || { log "purge: main's tree could not be read: nothing purged"; return 1; }
        while IFS= read -r -d '' line; do
          # "<mode> <type> <blob>\t<path>": a regular file only (a symlink or anything else: not confirmed)
          [[ $line =~ ^(100644|100755)\ blob\ ([0-9a-f]{40})$'\t'(.+)$ ]] && on[${BASH_REMATCH[3]}]=${BASH_REMATCH[2]}
        done < "$PG_DIR/tree"
      fi
      while IFS=$'\t' read -r seq path blob len; do
        [[ $seq =~ ^[1-9][0-9]{0,15}$ && $path =~ $SUB_RE && $blob =~ ^[0-9a-f]{40}$ ]] || continue
        mb=${on[$path]:-}; [[ -n $mb ]] || continue   # not on main as fetched: not confirmed
        if [[ $mb == "$blob" || $path != proofs/* ]]; then
          jq -nc --argjson s "$seq" --arg p "$path" '{seq: $s, path: $p, reason: "already_on_main"}' >> "$PG_DIR/confirmed"
        elif [[ $len =~ ^[0-9]{1,9}$ ]]; then
          # (out of time: what is confirmed so far is sent, without the cursors: the rest is offered again)
          (( ms_end - $(date +%s) >= 15 )) || { whole=0; break; }
          # (a proof not judged for want of time: as above, the offer not whole, its cursors not moved past it)
          res=$(pg_len "$mb" "$len") || { (( $? == 2 )) && { whole=0; break; }; continue; }
          [[ $res =~ ^not_shorter\ ([0-9]+)$ ]] || continue
          jq -nc --argjson s "$seq" --arg p "$path" --argjson l "$len" --argjson m "${BASH_REMATCH[1]}" \
            '{seq: $s, path: $p, reason: "not_shorter", len: $l, mainLen: $m}' >> "$PG_DIR/confirmed"
        fi
      done < "$PG_DIR/cands.tsv"
    fi
    k=$(wc -l < "$PG_DIR/confirmed")
    # the confirmations, and (the offer judged whole) its cursors: stored together, or neither
    if (( k > 0 )); then
      jq -sc --arg c "$PC" --arg o "$(date -u -d "@$pobs" +%Y-%m-%dT%H:%M:%SZ)" '{action: "purge_confirm", commit: $c, observedAt: $o, confirmed: .}' \
        "$PG_DIR/confirmed" > "$PG_DIR/req.json" || return 1
    else printf '{"action":"purge_confirm","confirmed":[]}' > "$PG_DIR/req.json"; fi
    if (( whole )); then
      jq '{cursor, tail} | with_entries(select(.value | type == "number"))' <<< "$ans" > "$PG_DIR/marks.json" &&
        jq -sc '.[0] + .[1]' "$PG_DIR/req.json" "$PG_DIR/marks.json" > "$PG_DIR/req2.json" &&
        mv -f "$PG_DIR/req2.json" "$PG_DIR/req.json" || return 1
    fi
    if (( k > 0 || whole )); then
      res=$(main_api "$PG_DIR/req.json") && jq -e '.ok == true and (.rejected | type == "array")' <<< "$res" > /dev/null 2>&1 ||
        { log "purge: the confirmations were not answered (nothing is rejected that the site did not answer for)"; return 1; }
      [[ -z $(jq -r '.skipped // ""' <<< "$res") ]] || { log "purge: confirmations not taken ($(jq -r .skipped <<< "$res"))"; return 0; }
      rej=$(jq '.rejected | length' <<< "$res"); conf=$(( conf + rej ))
      # (this checkout's paths are offered again until a round that named them was confirmed whole)
      (( round == 1 && whole )) && { echo "$C0" > "$lastf.tmp" && mv "$lastf.tmp" "$lastf"; } 2> /dev/null
    else rej=0; fi
    (( n == 0 )) || log "purge: round $round: $n offered, $k confirmed on main ${PC:0:12}, $rej rejected"
    (( whole )) || break
    cur=$(jq -r '.cursor // 0' <<< "$ans")
    # (the sweep reached the end of the queue, and the tail was drained: a tail cut by its share of the scan is asked
    # for again, whatever the sweep's place)
    [[ $cur == 0 && $(jq -r 'if .tailDone == false then "no" else "yes" end' <<< "$ans") == yes ]] && break
  done
  log "purge: $conf queued receipt(s) rejected as on main"
  return 0
}
# purge_bounded <seconds>: purge_run in a process of its own, never holding --main-sync's lock (fd 9), stopped at the
# end of that budget exactly as ms_bounded stops a sync: its own deadline 6 s before the end (every bounded call of it,
# run_grp with at most 2 s to KILL, over 4 s before the end), then kill_bounded (TERM to it, every process under it and
# every process group of theirs, a leader-less one too, KILL within 2 s): no git helper of it outlives it, none keeps the
# lock from the next --main-sync
purge_bounded() {
  local b=$1 end pid
  end=$(( $(date +%s) + b ))
  ( exec 9>&-; ms_end=$(( end - 6 )); purge_run ) & pid=$!
  while kill -0 "$pid" 2> /dev/null && (( $(date +%s) < end - 3 )); do command sleep 0.2; done
  if kill -0 "$pid" 2> /dev/null; then
    log "purge: ran out of its ${b} s: stopped"
    kill_bounded 2 "$pid"
  fi
  wait "$pid"
  rm -rf "${PG_DIR:?}" "${MS_DIR:?}"; return 0
}
if [[ ${1:-} == --main-sync ]]; then
  b=${SITE_MAIN_SYNC_FULL_SECONDS:-1500}; [[ $b =~ ^[0-9]+$ ]] || b=1500; b=$(( 10#$b ))
  d=${SITE_DEADLINE:-0}; [[ $d =~ ^[0-9]+$ ]] || d=0; d=$(( 10#$d ))
  (( d == 0 || d >= $(date +%s) + b )) || b=$(( d - $(date +%s) ))
  (( b > 6 )) || { log "main index: no time for a sync before the deadline"; exit 0; }
  ms_bounded full "$b"
  # then the queue's purge, confirmed on main as this job fetches it (above), in its own budget
  if [[ ${SITE_PURGE:-1} != 0 ]]; then
    # The site offers candidates only from an index observed within the purge's freshness (lib/mainpurge.ts
    # PURGE_MAX_AGE_MS, 5 minutes), and a sync's observation is its fetch of main, before it began: a sync that took
    # longer (a full load: about 10 minutes) left an index too old for the purge right after it ("nothing offered
    # (no_index)"). So, when the sync took SITE_PURGE_REOBSERVE seconds (120) or more: main fetched again (in a later
    # second: ordered after the sync's own observation), then a sync as a claim run's (delta mode: never a full load,
    # never a takeover of another sync, no fetch of its own) of ONE call at most (MS_MAX_CALLS=1: a confirmation or a
    # one-chunk delta, each applied and published in one transaction, so nothing is ever left pending; a larger delta is
    # left to the next sync), in a short budget of its own (SITE_PURGE_RESYNC_SECONDS, 90)
    r=${SITE_PURGE_REOBSERVE:-120}; [[ $r =~ ^[0-9]+$ ]] || r=120; r=$(( 10#$r ))
    if (( $(date -u +%s) - MAIN_OBSERVED >= r )); then
      while (( $(date -u +%s) <= MAIN_OBSERVED )); do command sleep 0.1; done
      q=${SITE_PURGE_RESYNC_SECONDS:-90}; [[ $q =~ ^[0-9]+$ ]] || q=90; q=$(( 10#$q ))
      (( d == 0 || d >= $(date +%s) + q )) || q=$(( d - $(date +%s) ))
      if (( q >= 30 )); then
        t0=$(date +%s); MAIN_OBSERVED=$(date -u +%s)
        if run_grp $(( q / 3 )) 3 "${G[@]}" "${SYNC_FETCH[@]}" origin "+refs/heads/main:$MAIN_REF"; then
          q=$(( q - ($(date +%s) - t0) ))
          if (( q >= 20 )); then MS_MAX_CALLS=1 ms_bounded delta "$q"; else log "main index: no time left to confirm the index before the purge"; fi
        else
          log "main index: main could not be fetched again before the purge"
        fi
      else
        log "main index: no time to observe main again before the purge"
      fi
    fi
    p=${SITE_PURGE_SECONDS:-180}; [[ $p =~ ^[0-9]+$ ]] || p=180; p=$(( 10#$p ))
    (( d == 0 || d >= $(date +%s) + p )) || p=$(( d - $(date +%s) ))
    if (( p > 20 )); then purge_bounded "$p"; else log "purge: no time before the deadline"; fi
  fi
  exit 0
fi

# --- credit (both modes) ---------------------------------------------------------------------------------------------
# held_due <landed commit> <path>: 0 and the due epoch when the file's statement (or reduction) reached main less than
# HOLD_HOURS before that commit (its own or earlier, any path); 1 when not held. Scans cached per commit.
held_due() {
  local c=$1 p=$2 f="$BC/added.$1" at pre root cand t due=0
  if [[ ! -f $f ]]; then
    at=$("${G[@]}" log -1 --format=%ct "$c") || return 2
    { "${G[@]}" diff --no-renames --name-only --diff-filter=A "$c^1" "$c" | awk -v t="$at" '{ print $0 "\t" t }' &&
      "${G[@]}" log --no-renames --first-parent --diff-merges=first-parent --diff-filter=A --name-only --format='@%ct' \
        --since="$(date -u -d "@$(( at - HOLD_HOURS * 3600 ))" +%Y-%m-%dT%H:%M:%SZ)" "$c^1" -- statements reductions |
        awk '/^@/ { t = substr($0, 2); next } NF { print $0 "\t" t }'
    } > "$f.tmp" && printf '%s\n' "$at" > "$f.at" && mv -f "$f.tmp" "$f" || { rm -f "$f.tmp"; return 2; }
  fi
  [[ $p == proofs/* || $p == reductions/* ]] || return 1
  at=$(cat "$f.at"); root=$(root_of "$(basename "$p" .lean)"); pre=$(prerequisite_of "$p") || pre=""
  for cand in "$pre" "statements/$root.lean"; do
    [[ -n $cand ]] || continue
    t=$(awk -F'\t' -v p="$cand" '$1 == p { print $2; exit }' "$f")
    if [[ $t =~ ^[0-9]+$ ]] && (( t + HOLD_HOURS * 3600 >= at && t + HOLD_HOURS * 3600 > due )); then due=$(( t + HOLD_HOURS * 3600 )); fi
  done
  (( due > 0 )) || return 1
  printf '%s\n' "$due"
}
# credit_one <seq> <path> <landed commit> <status: added|modified>: prints the credit state (ok | owed | held <due> |
# withheld | refused) after sending the file's credit to the ledger when it is due and unflagged. refused: the ledger's
# answer is final (the errors tools/credit.sh treats as final: unknown problem, bad reduction...), never sent again; any
# other failure is owed, sent again by the sweep. not_formalized_yet is owed, not refused: the Worker answers it from its
# build-time catalogue, so a statement formalized after the last deploy is credited once a later deploy has it
credit_one() {
  local seq=$1 p=$2 c=$3 st=$4 due rc fr out at
  due=$(held_due "$c" "$p"); rc=$?
  if (( rc == 2 )); then echo owed; return; fi   # the history could not be read: tried again by the sweep
  if (( rc == 0 )); then
    if (( $(date -u +%s) < due )); then echo "held $due"; return; fi
    flagged_on refs/batch/main "$(root_of "$(basename "$p" .lean)")"; fr=$?
    if (( fr == 0 )); then echo withheld; return; fi
    if (( fr == 2 )); then echo "held $(( $(date -u +%s) + 7200 ))"; return; fi   # the flags could not be read: later
  fi
  # mergedAt: the landing commit's time (the site scores the credit at that time, lib/points.ts pointsAtMerge; without
  # it, when the site recorded the landing)
  at=$("${G[@]}" log -1 --format=%ct "$c" 2>/dev/null) || at=""
  if [[ $at =~ ^[0-9]+$ ]]; then at=$(date -u -d "@$at" +%Y-%m-%dT%H:%M:%SZ); else at=""; fi
  out=$(curl -sS -m 30 -H 'Content-Type: application/json' --data-binary \
    "$(jq -nc --arg o "$(token)" --argjson r "$seq" --arg c "$c" --arg s "$st" --arg at "$at" \
      '{oidc: $o, receipt: $r, mergeSha: $c, status: $s} + (if $at == "" then {} else {mergedAt: $at} end)')" \
    "$SITE/api/verdict" 2>/dev/null) || out=""
  if jq -e '.ok == true' <<< "$out" > /dev/null 2>&1; then echo ok
  elif jq -e '.error | IN("unknown_problem", "unknown_step", "unknown_target", "bad_reduction", "too_many_reductions",
       "not_a_single_new_file", "not_a_proof", "hyps_out_of_range", "bad_request")' <<< "$out" > /dev/null 2>&1; then
    log "receipt $seq ($p): credit refused for good: ${out:0:160}"; echo refused
  else log "receipt $seq ($p): credit not recorded: ${out:0:160}"; echo owed; fi
}
credit_json() {  # stdin: "<seq> <state> [<due epoch>]" lines -> the credit action's results
  jq -Rsc 'split("\n") | map(select(length > 0) | split(" ")) |
    map({seq: (.[0] | tonumber), credit: .[1]} + (if .[2] then {due: (.[2] | tonumber | todate)} else {} end))'
}

if [[ ${1:-} == --sweep ]]; then
  ans=$(queue_api '{"action": "owed", "limit": 200}') || die "cannot read the credit still owed"
  : > "$BC/credits"
  while IFS=$'\t' read -r seq p c; do
    [[ $seq =~ ^[0-9]+$ && $c =~ ^[0-9a-f]{40}$ ]] || continue
    # (a landing commit not on main: put back two hours as owed, else it stays first in line for every sweep)
    if ! "${G[@]}" merge-base --is-ancestor "$c" refs/batch/main 2>/dev/null; then
      log "receipt $seq: $c is not on main"; printf '%s owed\n' "$seq" >> "$BC/credits"; continue
    fi
    on_tree "$c^1" "$p"; ot=$?
    if (( ot == 2 )); then log "receipt $seq: whether $p replaced a file could not be read"; printf '%s owed\n' "$seq" >> "$BC/credits"; continue; fi
    st=added; (( ot == 0 )) && st=modified
    printf '%s %s\n' "$seq" "$(credit_one "$seq" "$p" "$c" "$st")" >> "$BC/credits"
  done < <(jq -r '.files[] | [.seq, .path, .landedSha] | @tsv' <<< "$ans")
  [[ -s $BC/credits ]] || { log "no credit owed"; exit 0; }
  queue_api "$(jq -nc --argjson r "$(credit_json < "$BC/credits")" '{action: "credit", results: $r}')" > /dev/null ||
    die "could not record the credit states"
  log "credit sweep: $(awk '{ print $2 }' "$BC/credits" | sort | uniq -c | tr '\n' ' ')"
  exit 0
fi
[[ $SPLIT != work ]] || credit_one() { split_forbidden "a credit was about to be sent"; }

# --- one claim -------------------------------------------------------------------------------------------------------
CLAIM="c$(date -u +%Y%m%d%H%M%S)$RANDOM$RANDOM"
# SITE_DEADLINE (epoch seconds; tools/batch_pr.sh passes its loop's end plus SITE_DEADLINE_AFTER_LOOP): the run reports
# before it, so the job is never killed with a claim unreported. Nothing is claimed, and no check started, unless a
# check (SITE_CHECK_MAX, 3600 s: tools/batch_check.sh's 3400 s limit and the rest) can end before it; nothing is pushed
# after it. The files not done go back to the queue, keeping their place, with no keep (not their doing).
# (every whole number from the environment read as decimal, 10#: a leading zero (0800) would be octal, or an error, in
# bash's arithmetic)
deadline=${SITE_DEADLINE:-0}; [[ $deadline =~ ^[0-9]+$ ]] || deadline=0; deadline=$(( 10#$deadline ))
# (SITE_SPLIT=work and land: the claim is the claim job's, read from claim.json and checked against its digest; work's
# deadline is the claim job's; land first waits for the work run, found through GitHub's API: split_work_run)
if [[ $SPLIT == work || $SPLIT == land ]]; then split_load; [[ $SPLIT == work ]] && deadline=$SPLIT_DEADLINE; fi
[[ $SPLIT != land ]] || split_work_run
check_max=${SITE_CHECK_MAX:-3600}; [[ $check_max =~ ^[0-9]+$ ]] || check_max=3600; check_max=$(( 10#$check_max ))
time_left() { (( deadline == 0 || $(date +%s) + ${1:-0} <= deadline )); }   # $1 seconds still to be had before it
# The lease (an hour) is renewed every SITE_RENEW_SECONDS (600) while this run lasts, not only between phases and before
# each push: one Lean check may take most of an hour (LANES at a time, up to SITE_BATCH_MAX files), and a lapsed lease
# hands the files to another job, which checks them all again. Not a child of this shell (the checks' `wait` must not
# wait for it); it stops with the run (EXIT: it and anything it runs, a request in flight included, are killed and
# waited for, so no renewal outlives the run), or by itself once this shell is gone. SITE_RENEW_SECONDS is clamped to
# 60..1800 (not a whole number: 600): a renewal loop with no pause would hammer the site, and one rarer than half the
# lease would let it lapse. The site renews only a lease that has not run out (lib/submitstore.ts renew): a renewal
# never revives a lapsed claim.
renew_every=${SITE_RENEW_SECONDS:-600}; [[ $renew_every =~ ^[0-9]{1,6}$ ]] || renew_every=600
renew_every=$(( 10#$renew_every < 60 ? 60 : 10#$renew_every > 1800 ? 1800 : 10#$renew_every ))
kill_tree() {  # $1 and every process under it: TERM to all, then KILL to those still there after up to 2 s
  local all=() todo=("$1") p c k
  while (( ${#todo[@]} )); do
    p=${todo[0]}; todo=("${todo[@]:1}"); all+=("$p")
    for c in $(ps -o pid= --ppid "$p" 2>/dev/null); do todo+=("$c"); done
  done
  kill "${all[@]}" 2>/dev/null
  for (( k = 0; k < 20; k++ )); do kill -0 "${all[@]}" 2>/dev/null || return 0; command sleep 0.1; done
  kill -KILL "${all[@]}" 2>/dev/null; return 0
}
renewal_stop() {
  local p k
  : > "$BC/renewal.stop" 2>/dev/null
  [[ -s $BC/renewal.pid ]] || return 0
  for p in $(cat "$BC/renewal.pid"); do   # (remote: two loops, one pid a line)
    kill_tree "$p"
    for (( k = 0; k < 100; k++ )); do kill -0 "$p" 2>/dev/null || break; command sleep 0.1; done
  done
  rm -f "$BC/renewal.pid"
}
# (SITE_SPLIT=land: no check runs there; its own budget, SITE_SPLIT_LAND_MIN, else every file back keeping its place)
# (SITE_SPLIT=work: one try on the checking server and its tail, SITE_SPLIT_WORK_MIN (2400), not a claim's local checks;
# else nothing is sent and an empty result.json says so: the land job gives every file back, keeping its place)
if [[ $SPLIT == land ]]; then time_left "$land_min" || { SPLIT_NOTIME=1; log "land: the job's deadline is too near (SITE_SPLIT_LAND_MIN, ${land_min}s): every file back, keeping its place"; }
elif [[ $SPLIT == work ]]; then
  work_min=${SITE_SPLIT_WORK_MIN:-2400}; [[ $work_min =~ ^[0-9]{1,6}$ ]] || work_min=2400
  time_left "$(( 10#$work_min ))" || { SPLIT_NOTIME=1; log "work: the claim's deadline is too near (SITE_SPLIT_WORK_MIN, ${work_min}s): nothing sent"; }
else time_left "$check_max" || { log "the run's deadline is too near for a claim's checks: nothing claimed"; exit 0; }; fi
if [[ ${SITE_MAIN_SYNC:-1} != 0 && $SPLIT != work && $SPLIT != land ]]; then   # the site's index of main (above): a delta, before the claim, in its budget
  b=${SITE_MAIN_SYNC_SECONDS:-60}; [[ $b =~ ^[0-9]+$ ]] || b=60; b=$(( 10#$b ))
  if (( b > 0 )) && time_left $(( check_max + b )); then ms_bounded delta "$b" || true
  else log "main index: no time for a sync before this claim's checks"; fi
  time_left "$check_max" || { log "the run's deadline is too near for a claim's checks: nothing claimed"; exit 0; }
fi
# --- the remote checking server (tools/leanfast.py; on only with SITE_REMOTE_WAVES=1 and LEANFAST_URL, LEANFAST_KEY_ID,
# LEANFAST_SECRET all set: else every line below "remote" is skipped and the claim is checked here, as before) ---------
# The claim is sized to the server's room (GET /v1/capacity), its files sent at once (one POST per round, ordered by
# receipt: order = receivedAt in ms * 1000 + seq mod 1000; client_batch_id = the claim and round, so a retried POST
# never queues twice; try_timeout_s SITE_REMOTE_TRY_TIMEOUT, 1800; lease_s SITE_REMOTE_LEASE, 900, kept by the event
# polls and the renewal below), with no phase barrier for a file whose prerequisite is not in the claim (remote_checks).
#   SITE_REMOTE_ACCEPT  check (default): a file the server accepts is still checked here (tools/batch_check.sh, the
#                       official verdict; the server's accept is check.sh's only with its parity checks and a pinned
#                       snapshot, which check mode does not rely on); its rejections (a genuine Lean error) are final.
#                       land: a new file the server accepts with parity and a pinned snapshot lands without that check
#                       (and a proof replacing one on main the server weighed by the shortest-proof rule: r_replace_meta),
#                       in waves (BATCH_WAVE_SECONDS, 150), and its proofs follow in a later round.
#   SITE_REMOTE_FAULT   defer (default): a check on the server that ran Lean on the file (or its lint or compile) and
#                       ended with no verdict (a fault, a timeout outside Lean's own) is a runner failure, as one here:
#                       back to the queue with runnerFault, no try used, at most SITE_RUNNER_FAULTS (3) times a file; a
#                       file that has had that many is checked here, never sent; what never reached Lean (a POST
#                       refused, no room, a lost batch, the server silent, a job cancelled or never started, a sync
#                       busy, leanfast's daemon not answering, a server fault before the compile step) goes back, no
#                       try used, uncounted (block: a week at most); local: checked here instead (Guillaume's client's
#                       plan). A lint fault, or a parity one (main's tools/check.sh changed), is always checked here
#                       (the official lint gives the author the reason).
# The remote path needs the second-try site (slow, attempts and runnerFaults: tools/site_batch_remote.sh defers on
# them): with SITE_SECOND_TRY=0 it is off whatever SITE_REMOTE_WAVES says (no capacity call, no lease renewals).
# The server unreachable or full (room 0): only the submissions with a file reported needsLocal (below), at most
# SITE_NEEDS_LOCAL_MAX (10) files, are claimed (needsLocalOnly) and checked here, as on main, so those drain while the
# server cannot take the rest. The cap is the claim's n, as SITE_BATCH_MAX: the site claims whole submissions only (a
# proof travels with its statement; two jobs never split one), and the first one always, so a single marked submission
# of more files than the cap is claimed alone, whole (up to the door's 200 files, as a SITE_BATCH_MAX claim may be);
# after the first, none that would pass it. Not split per file, on purpose: a part of a submission checked here while
# the rest waits elsewhere would break that rule. Under SITE_NO_LOCAL_LEAN=1 nothing is claimed (SITE_REMOTE_FAULT=local, unreachable:
# the whole claim is checked here instead, as before). A claim may still hold more files than the room (whole
# submissions): tools/site_batch_remote.sh sends them in parts that fit.
# The server failing before any file of the claim was sent: exit 7 (back off), below.
# SITE_NO_LOCAL_LEAN=1 (a runner that must never run a submission's Lean: the rented, self-hosted runners; batch-pr.yml
# sets it for every runner that is not GitHub-hosted): nothing is compiled or elaborated here. It needs the remote path
# in land mode (else exit 9 before anything is claimed: no check anywhere); every file that would be checked here (a
# runner-fault cap, a check alone owed, a lint or parity fault, an accept that cannot land, SITE_REMOTE_FAULT=local,
# which it turns into defer, ...) goes back unchecked: "needs hosted runner: <why>", keeping its place (no try,
# runnerFault or week used; tried again after SITE_NO_LOCAL_ROUTED_RETRY, 300 s, when the site echoes noLocal, else
# after SITE_NO_LOCAL_RETRY, 3600 s), reported with needsLocal, and the claim asks the site for noLocal: a submission
# with such a file is left to a claim without it (a GitHub-hosted lane). On any runner, a deferral keeps needsLocal while
# the file still needs a check with Lean on a runner (needs_lean: a check alone owed, the runner-fault cap, a reason of
# its own to be checked here that the deadline or a stopped landing left unchecked); any other clears it.
# OMA_NO_LOCAL_CHECKS=1: the runner's own hard switch, read from this process's environment only (the rented runner sets
# it in its .env or service environment, so every step of every job on it has it; it is no repository variable, and no
# workflow sets or clears it). It implies SITE_NO_LOCAL_LEAN=1 (all of the above) and forces SITE_REMOTE_ACCEPT=land and
# SITE_REMOTE_FAULT=defer whatever the repository's variables say: without the checking server (SITE_REMOTE_WAVES=1,
# LEANFAST_*, SITE_SECOND_TRY not 0) exit 9 before anything is claimed. tools/batch_check.sh and tools/check.sh refuse
# to start under it.
OMA_NOLOCAL=0; [[ ${OMA_NO_LOCAL_CHECKS:-0} == 0 ]] || OMA_NOLOCAL=1   # (anything but 0 or unset: on, fail closed)
nl_src="no Lean on this runner"
if [[ -n $SPLIT ]]; then   # (the split: the checks are the rented runner's, on the checking server only; tools/site_split.sh)
  SITE_NO_LOCAL_LEAN=1; SITE_REMOTE_ACCEPT=land; SITE_REMOTE_FAULT=defer
  nl_src="SITE_SPLIT=$SPLIT, the site lane split: no Lean on its runners"
fi
if (( OMA_NOLOCAL )); then
  SITE_NO_LOCAL_LEAN=1; SITE_REMOTE_ACCEPT=land; SITE_REMOTE_FAULT=defer
  nl_src="OMA_NO_LOCAL_CHECKS=1, this runner's own switch: no Lean on this runner"
  log "OMA_NO_LOCAL_CHECKS=1: no Lean on this runner; SITE_NO_LOCAL_LEAN=1, SITE_REMOTE_ACCEPT=land and SITE_REMOTE_FAULT=defer forced"
fi
REMOTE=0; r_backoff=0; LF=(python3 -I "$ROOT/tools/leanfast.py")
NOLOCAL=0; [[ ${SITE_NO_LOCAL_LEAN:-0} == 0 ]] || NOLOCAL=1   # (anything but 0 or unset: on, fail closed)
nolocal_retry=${SITE_NO_LOCAL_RETRY:-3600}; [[ $nolocal_retry =~ ^[0-9]{1,6}$ ]] || nolocal_retry=3600; nolocal_retry=$(( 10#$nolocal_retry ))
[[ ${SITE_REMOTE_WAVES:-0} == 1 && -n ${LEANFAST_URL:-} && -n ${LEANFAST_KEY_ID:-} && -n ${LEANFAST_SECRET:-} ]] && REMOTE=1
if (( REMOTE )) && [[ ${SITE_SECOND_TRY:-1} == 0 ]]; then   # (second_try_ok, below, can never hold: so the server is not asked)
  REMOTE=0; log "SITE_SECOND_TRY=0: the checking server is not used; this claim is checked here"
fi
# (SITE_SPLIT=land: a claim made already is never left to lapse for it: every file back, keeping its place, split_gate)
if [[ $SPLIT == land ]] && (( ! REMOTE )); then SPLIT_NOREMOTE=1; log "land: the checking server is not set up (SITE_REMOTE_WAVES=1, LEANFAST_*): nothing is looked up"
elif (( NOLOCAL )) && { (( ! REMOTE )) || [[ ${SITE_REMOTE_ACCEPT:-check} != land ]]; }; then
  log "error: SITE_NO_LOCAL_LEAN=1 ($nl_src) needs the checking server in land mode (SITE_REMOTE_WAVES=1, SITE_REMOTE_ACCEPT=land, LEANFAST_URL, LEANFAST_KEY_ID, LEANFAST_SECRET; SITE_SECOND_TRY not 0): nothing claimed, nothing checked"
  exit 9
fi
claim_n=${SITE_BATCH_MAX:-100}; LOCAL_ONLY=0
# (0: claim nothing. The site reads a claim's n of 0 as its default, 100, so n 0 is never sent)
if [[ $claim_n =~ ^0+$ ]]; then log "SITE_BATCH_MAX=0: nothing claimed"; exit 0; fi
if (( REMOTE )); then
  source "$ROOT/tools/site_batch_remote.sh" || die "cannot load tools/site_batch_remote.sh"
  # (the server batches' leases are renewed at least every lease_s / 3, the site's claim still every renew_every)
  r_lease=$(r_num "${SITE_REMOTE_LEASE:-}" 900 60 7200)
  room=""
  [[ $SPLIT == work || $SPLIT == land ]] ||
  room=$(r_lf 35 capacity 2>/dev/null | jq -r 'if .status == 200 and (.body.room | type) == "number" and .body.room >= 0 then .body.room | floor else "" end' 2>/dev/null) || room=""
  if [[ $SPLIT == work || $SPLIT == land ]]; then :   # (the claim, sized by the claim job, is read from claim.json)
  elif [[ ! $room =~ ^[0-9]+$ ]] && [[ ${SITE_REMOTE_FAULT:-defer} == local ]] && (( ! NOLOCAL )); then
    log "the checking server did not answer (capacity): this claim is checked here"; REMOTE=0
  elif [[ ! $room =~ ^[0-9]+$ ]] || (( room == 0 )); then
    cw="did not answer (capacity)"; [[ $room =~ ^[0-9]+$ ]] && cw="has a full queue (room 0)"
    (( ! NOLOCAL )) || { log "the checking server $cw: nothing claimed"; exit 0; }
    # (a runner with Lean: the files no runner without it may check, needsLocal, need no server; claimed alone, a few,
    # and checked here as on main, so they drain while the server is down or full. The rest waits for the server)
    nl_max=${SITE_NEEDS_LOCAL_MAX:-10}; [[ $nl_max =~ ^[0-9]{1,6}$ ]] && (( 10#$nl_max >= 1 )) || nl_max=10; nl_max=$(( 10#$nl_max ))
    [[ $claim_n =~ ^[0-9]{1,6}$ ]] && (( 10#$claim_n < nl_max )) && nl_max=$(( 10#$claim_n ))
    claim_n=$nl_max; LOCAL_ONLY=1; REMOTE=0
    log "the checking server $cw: only files that need a check with Lean on a runner (needsLocal) are claimed, up to $claim_n, and checked here"
  else [[ $claim_n =~ ^[0-9]{1,6}$ ]] && (( room >= 10#$claim_n )) || claim_n=$room; log "the checking server has room for $room files: claiming up to $claim_n"; fi
fi
rm -f "$BC/renewal.stop" "$BC/remote.batches" "$BC/remote.done" "$BC/remote.pending"
# (remote: the claim's batches on the checking server still open are cancelled on any exit, die and signals included)
# (the renewal loops stopped first, so none races the cancels; r_exit then cancels with a budget of its own)
if [[ $SPLIT == claim ]]; then trap split_claim_trap EXIT
elif (( REMOTE )); then trap 'renewal_stop; r_exit' EXIT; else trap renewal_stop EXIT; fi
if (( ! REMOTE )); then
( main_pid=$$; ( trap 'kill "$s" 2>/dev/null; exit 0' TERM
    while kill -0 "$main_pid" 2>/dev/null; do
      command sleep "$renew_every" & s=$!; wait "$s"   # (the program: never a shell function named sleep)
      kill -0 "$main_pid" 2>/dev/null && [[ ! -e $BC/renewal.stop ]] || break
      queue_api "$(jq -nc --arg c "$CLAIM" '{action: "renew", claim: $c}')" > /dev/null 2>&1 || true
    done ) > /dev/null 2>&1 & echo $! > "$BC/renewal.pid" )
else
# (remote: two loops, neither waiting for the other: the site's claim every renew_every, as in the loop above (a slow
# or failing site renewal holds up only itself); the leases of this claim's batches on the checking server still open
# (in $BC/remote.batches, not in remote.done) every lease_s / 3 from the start of the last round of renewals, all
# renewed at once, each call cut at 15 s, so a round never takes more than 15 s of the lease_s / 3 (20 s at least))
# (SITE_SPLIT=work: not the site's: the site_renew job keeps the claim's lease, the rented runner has no token)
[[ $SPLIT == work ]] ||
( main_pid=$$; ( trap 'kill "$s" 2>/dev/null; exit 0' TERM
    while kill -0 "$main_pid" 2>/dev/null; do
      command sleep "$renew_every" & s=$!; wait "$s"
      kill -0 "$main_pid" 2>/dev/null && [[ ! -e $BC/renewal.stop ]] || break
      queue_api "$(jq -nc --arg c "$CLAIM" '{action: "renew", claim: $c}')" > /dev/null 2>&1 || true
    done ) > /dev/null 2>&1 & echo $! > "$BC/renewal.pid" )
( main_pid=$$; ( trap 'kill "$s" 2>/dev/null; exit 0' TERM
    due=$(( $(date +%s) + r_lease / 3 ))
    while kill -0 "$main_pid" 2>/dev/null; do
      d=$(( due - $(date +%s) )); command sleep "$(( d < 1 ? 1 : d ))" & s=$!; wait "$s"
      kill -0 "$main_pid" 2>/dev/null && [[ ! -e $BC/renewal.stop ]] || break
      due=$(( $(date +%s) + r_lease / 3 )); rn=()
      if [[ -s $BC/remote.batches ]]; then
        while read -r b; do
          [[ $b =~ ^[A-Za-z0-9_-]{1,80}$ ]] || continue
          grep -qxF -- "$b" "$BC/remote.done" 2> /dev/null && continue
          timeout -k 2 15 "${LF[@]}" renew "$b" > /dev/null 2>&1 & rn+=($!)
        done < "$BC/remote.batches"
      fi
      (( ${#rn[@]} )) && wait "${rn[@]}"
    done ) > /dev/null 2>&1 & echo $! >> "$BC/renewal.pid" )
fi
# (main: the commit of main this run fetched; the site rejects a proof as filed early at the claim only from an index of
# exactly that commit: lib/submitstore.ts PREREQ_HOLD_MAX_HOURS)
# (SITE_SPLIT=work and land: the claim job's claim, as the site answered it, from claim.json)
if [[ $SPLIT == work || $SPLIT == land ]]; then ans=$SPLIT_ANS; else
MAIN_AT=$("${G[@]}" rev-parse refs/batch/main 2>/dev/null) || MAIN_AT=""
# (SITE_NO_LOCAL_LEAN=1: noLocal, so the site leaves out the submissions with a file reported needsLocal)
# (the checking server down or full, on a runner with Lean: needsLocalOnly, only the submissions with such a file)
# (SITE_SPLIT=claim: the claim id written before the request, its receipts as soon as the answer comes (SITE_SPLIT_ACQUIRED):
# the claim job's give-back finds them even when this step is killed before its outputs are written)
split_acquired() {
  [[ $SPLIT == claim && -n ${SITE_SPLIT_ACQUIRED:-} ]] || return 0
  printf 'claim=%s\nreceipts=%s\nneedloc=%s\n' "$CLAIM" "${1:-}" "${2:-}" > "$SITE_SPLIT_ACQUIRED.tmp" && mv -f "$SITE_SPLIT_ACQUIRED.tmp" "$SITE_SPLIT_ACQUIRED" ||
    log "the claim's record for its give-back could not be written ($SITE_SPLIT_ACQUIRED)"
}
split_acquired
rm -f "$BC/claim.retried"
ans=$(QA_MARK="$BC/claim.retried" queue_api "$(jq -nc --arg c "$CLAIM" --argjson n "$claim_n" --arg m "$MAIN_AT" --argjson nl "$NOLOCAL" --argjson lo "$LOCAL_ONLY" \
  '{action: "claim", claim: $c, n: $n} + (if ($m | test("^[0-9a-f]{40}$")) then {main: $m} else {} end) + (if $nl == 1 then {noLocal: true} else {} end)
   + (if $lo == 1 then {needsLocalOnly: true} else {} end)')") || die "cannot claim from the site's queue"
SPLIT_AT=$(date +%s)
# Bounded diagnostic from the server. Keep source files and credentials out of Actions logs.
claim_diag=$(jq -r 'select((.claimState | IN("assigned","empty","unconfirmed")) and (.claimMs | type == "number")) | "state=\(.claimState) elapsed_ms=\(.claimMs | floor)"' <<< "$ans" 2>/dev/null) || claim_diag=""
[[ -z $claim_diag ]] || log "queue claim: $claim_diag"
# (its receipts, and those the site stores needsLocal for: a give-back keeps that mark)
split_acquired "$(jq -r '[.files[]?.seq | numbers | floor | tostring] | join(" ")' <<< "$ans" 2>/dev/null)" \
  "$(jq -r '[.files[]? | select(.needsLocal == true) | .seq | numbers | floor | tostring] | join(" ")' <<< "$ans" 2>/dev/null)"
fi
# (an empty answer's reason, when the site gives one (no list of open pull requests, receipts refused): its own line, so
# the lane's whole-line match of "the site's queue is empty" (tools/site_lane.sh) still holds)
jq -e '.files | length > 0' <<< "$ans" > /dev/null || {
  why=$(jq -r '.note // empty | strings | gsub("[[:cntrl:]]"; " ") | .[0:300]' <<< "$ans" 2> /dev/null) || why=""
  [[ -z $why ]] || log "the site's claim answer: $why"
  # (split claim: an answer that may stand for a lost first answer's repeat (the site's reason, or not live) is marked,
  # so the claim step never reports the claim empty (such a repeat can hide files this claim holds): it tries again
  # with a fresh claim id if there is time, leaving this one as it is, else leaves the lane to the loop (batch-pr.yml))
  # (also an answer that came after a retry of the claim request: the first may still be taking files on the site; and
  # anything but a plain empty answer, live with an empty list of files: the claim step tries again only after that)
  if [[ $SPLIT == claim ]] && { [[ -n $why || -e $BC/claim.retried ]] ||
       ! jq -se 'length == 1 and (.[0] | .live == true and (.files | type == "array" and length == 0))' <<< "$ans" > /dev/null 2>&1; }; then
    split_out emptynote=1 || die "cannot write the job's outputs"
  fi
  log "the site's queue is empty"; exit 0
}
# (noLocal echoed: the site routes the files given back for a hosted runner to claims without it, so they come back
# soon (SITE_NO_LOCAL_ROUTED_RETRY, 300 s); not echoed (an older site): not before SITE_NO_LOCAL_RETRY, 3600 s, so a
# rented runner does not take them back again and again)
if (( NOLOCAL )) && jq -e '.noLocal == true' <<< "$ans" > /dev/null 2>&1; then
  nolocal_retry=${SITE_NO_LOCAL_ROUTED_RETRY:-300}; [[ $nolocal_retry =~ ^[0-9]{1,6}$ ]] || nolocal_retry=300; nolocal_retry=$(( 10#$nolocal_retry ))
elif (( NOLOCAL )); then
  log "the site does not leave the files that need a hosted runner out of this claim (no noLocal): they go back again, every ${nolocal_retry}s"
fi
if (( LOCAL_ONLY )) && ! jq -e '.needsLocalOnly == true' <<< "$ans" > /dev/null 2>&1; then
  log "the site does not know needsLocalOnly (an older site): this claim, of at most $claim_n files, is checked here"
fi
# (second_try_ok: set below, once the claim is read; 0 until then, so a report made before (the filing-order map not
# built) reads it set: next_local)
second_try_ok=0
declare -A SLOWREP=() RUNREP=() PASSED=() REPORTED=() ENVC=() NEEDLOC=() CHECKED=(); declare -a NLIN=() AT_MS=() SLOW=() ATTEMPTS=() RUNF=() SEQ=() ENTRY=() PATHS=() BLOB=() HANDLE=() AT=() AT_ISO=() AGENT=() MODEL=() KIND=() STATUS=() VERDICT=() REASON=() WAIT=() RETRY=() KEEP=() SUBM=() GROUP=() REFUSED=() CLAIMS=()
# a blocker that may clear (an earlier pull request or batch, a review flag): the file waits and is tried again, for a
# week from its first try; after that it is rejected (and can be sent again)
# The week counts from the receipt's first claim, not from when it was received: a receipt that sat unclaimed in a backlog
# for over a week has had no week of tries, and is never rejected at its first claim for waiting. Its first claim is the
# earliest of the claims the site lists as having held it (ids c<YYYYmmddHHMMSS>..., made below), this one aside: none,
# this is its first try (now); some, none of them readable, from when it was received (as before).
first_try() {  # $1 index -> epoch seconds the week counts from
  local c t first="" others=0 now; now=$(date +%s)
  for c in ${CLAIMS[$1]}; do
    [[ $c != "$CLAIM" ]] || continue
    others=1
    [[ $c =~ ^c([0-9]{4})([0-9]{2})([0-9]{2})([0-9]{2})([0-9]{2})([0-9]{2}) ]] || continue
    t=$(date -u -d "${BASH_REMATCH[1]}-${BASH_REMATCH[2]}-${BASH_REMATCH[3]} ${BASH_REMATCH[4]}:${BASH_REMATCH[5]}:${BASH_REMATCH[6]}" +%s 2>/dev/null) || continue
    if [[ -z $first ]] || (( t < first )); then first=$t; fi
  done
  if (( ! others )); then echo "$now"
  elif [[ -z $first ]]; then echo "${AT[$1]}"
  else (( first < AT[$1] )) && first=${AT[$1]}; (( first > now )) && first=$now; echo "$first"; fi
}
block() {  # $1 index, $2 reason, $3 seconds until it is tried again
  if (( $(date +%s) - $(first_try "$1") > 7 * 86400 )); then VERDICT[$1]=rejected; REASON[$1]="$2 (waited a week)"
  else VERDICT[$1]=defer; REASON[$1]=$2; RETRY[$1]=$(( $(date +%s) + $3 )); fi
}
# plan_block <index> <reason> <seconds> (plan(): an accept that cannot land yet for its context): block, as always;
# but in the site lane split's land job (SITE_SPLIT=land, tools/site_split.sh) the context may be the rented runner's
# doing (an oma_commit of its choosing, newer than START or not; a prerequisite of this claim it sent back by a cancel
# or a lapse), so never the week rule there: back keeping its place, or for a hosted runner after a few
# (split_box_back), as every other outcome the rented runner could have caused
plan_block() {
  if [[ $SPLIT == land ]]; then VERDICT[$1]=""; REASON[$1]=""; split_box_back "$1" "$2"; else block "$@"; fi
}
# Not the author's doing (main moved under the check, a refused push, state that could not be read): the file keeps its
# receipt, and so its place, and is tried again. Only the author's own failures (Lean, the lint, the statement, the
# rules) are rejections; a file rejected and sent again gets a new receipt (lib/submitcore.ts), behind those filed since.
# A refused push keeps the place only so long (KEEP, below): the site ends it after a few refusals or a day.
keep_place() {  # $1 index, $2 reason, $3 seconds until it is tried again (default 15 minutes)
  VERDICT[$1]=defer; REASON[$1]=$2; RETRY[$1]=$(( $(date +%s) + ${3:-900} ))
}
# SITE_NO_LOCAL_LEAN=1: a file that would be checked here goes back unchecked, keeping its place (no try, runnerFault or
# week used), reported with needsLocal (the site leaves its submission to a claim without noLocal: a hosted runner)
needs_hosted() {  # $1 index, $2 why
  keep_place "$1" "needs hosted runner: $2" "$nolocal_retry"; NEEDLOC[$1]=1
  log "${PATHS[$1]} (receipt ${SEQ[$1]}): needs hosted runner: $2"
}
# needs_lean <index>: a deferral is reported with needsLocal (the site keeps it from claims with noLocal) while the
# file still needs a check with Lean on a runner, on whatever runner it went back: given back for one (needs_hosted),
# or to be checked here for a reason of its own (own_local) and not checked (NEEDLOC: the deadline, a landing that
# stopped), or never to be sent to the checking server at its next claim (next_local). Any other deferral clears the
# mark: the file was checked, or the reason went away
# A file the site gave with its stored mark (needsLocal in the claim's answer, NLIN) keeps it on any deferral unless it
# was checked in this run (CHECKED: a verdict from Lean here, or the checking server's accept or rejection), whatever
# runner had it: so the fallback of a runner with Lean (needsLocalOnly, no remote path, LOCAL never set) that gives it
# back unchecked (the deadline, the filing order, a check alone it cannot make now) never drops it.
needs_lean() { [[ -n ${NEEDLOC[$1]:-} ]] || next_local "$1" || { [[ -n ${NLIN[$1]:-} ]] && [[ -z ${CHECKED[$1]:-} ]]; }; }
# own_local <index>: to be checked here (remote: LOCAL) for a reason of its own, not only for its prerequisite
own_local() { [[ -n ${LOCAL[$1]:-} && ${LOCALWHY[$1]:-} != "its prerequisite "*" is checked on the runner" ]]; }
# next_local <index>: at its next claim the file is owed a check alone (a second try: slow, counted now or before; or its
# last attempt: a deferral spends none) or has had SITE_RUNNER_FAULTS runner failures (counted now or before), so the
# checking server never gets it (tools/site_batch_remote.sh remote_checks); a pass in this run (slowPassed) clears the
# counts, not the attempts
next_local() {
  (( second_try_ok )) || return 1
  local s=$(( 10#${SLOW[$1]} )) f=$(( 10#${RUNF[$1]} ))
  [[ -n ${SLOWREP[$1]:-} ]] && s=$(( s + 1 ))
  [[ -n ${RUNREP[$1]:-} ]] && f=$(( f + 1 ))
  [[ -n ${PASSED[$1]:-} ]] && { s=0; f=0; }
  (( s > 0 || f >= runner_max || 10#${ATTEMPTS[$1]} >= max_attempts ))
}
N=0
while IFS= read -r row; do
  SEQ+=("$(jq -r .seq <<< "$row")"); PATHS+=("$(jq -r .path <<< "$row")"); HANDLE+=("$(jq -r .handle <<< "$row")")
  # the receipt's entry hash: its identity (a number can be handed out again after a restore; this hash cannot)
  ENTRY+=("$(jq -r '.entryHash // "" | select(test("^[0-9a-f]{64}$")) // ""' <<< "$row" 2>/dev/null)")
  SUBM+=("$(jq -r '.submission // ""' <<< "$row")")
  GROUP+=(" $(jq -r '[(.group // [])[] | numbers | tostring] | join(" ")' <<< "$row") ")   # its submission's receipts
  # every claim that has held this receipt, as the site recorded them ("landed earlier" below)
  CLAIMS+=("$(jq -r '[.claims // [] | .[] | strings | select(test("^[A-Za-z0-9_-]{1,64}$"))] | join(" ")' <<< "$row" 2>/dev/null)")
  AT+=("$(date -u -d "$(jq -r .receivedAt <<< "$row")" +%s 2>/dev/null || echo 0)")
  AT_MS+=("$(date -u -d "$(jq -r .receivedAt <<< "$row")" +%s%3N 2>/dev/null || echo 0)")   # (the server's order key)
  AT_ISO+=("$(date -u -d "@${AT[N]}" +%Y-%m-%dT%H:%M:%SZ)")   # whole seconds, as GitHub's times
  AGENT+=("$(jq -r '.agent | gsub("[^ -~]"; "")' <<< "$row")"); MODEL+=("$(jq -r '.model | gsub("[^ -~]"; "")' <<< "$row")")
  b=$(jq -j .content <<< "$row" | "${G[@]}" hash-object -w --stdin) || b=""
  BLOB+=("$b"); KIND+=(""); STATUS+=(A); VERDICT+=(""); REASON+=("")
  REFUSED+=("$(jq -r '.refused // 0 | numbers' <<< "$row" 2>/dev/null)")   # counted refusals of it so far (the site's)
  # its checks that went back for a second try (the site's sub_slow); "" when the site does not say (an older Worker)
  SLOW+=("$(jq -r 'if (.slow | type) == "number" and .slow >= 0 and .slow < 1e6 then (.slow | floor) else "" end' <<< "$row" 2>/dev/null)")
  # its attempts so far, this claim included (the site's sub_queue.attempts: faults and this claim)
  ATTEMPTS+=("$(jq -r 'if (.attempts | type) == "number" and .attempts >= 0 and .attempts < 1e6 then (.attempts | floor) else "" end' <<< "$row" 2>/dev/null)")
  # its checks that ended with no verdict (a runner failure) and went back without spending an attempt (sub_slow.f)
  RUNF+=("$(jq -r 'if (.runnerFaults | type) == "number" and .runnerFaults >= 0 and .runnerFaults < 1e6 then (.runnerFaults | floor) else "" end' <<< "$row" 2>/dev/null)")
  # its stored needsLocal mark (the site's sub_needs_local): kept on a deferral unless it is checked (needs_lean)
  NLIN+=("$(jq -r 'if .needsLocal == true then 1 else "" end' <<< "$row" 2>/dev/null)")
  if [[ $b != "$(jq -r .gitBlob <<< "$row")" ]]; then VERDICT[N]=rejected; REASON[N]="the content does not match its receipt"; fi
  N=$(( N + 1 ))
done < <(jq -c '.files[]' <<< "$ans")
log "claim $CLAIM: $N files (receipts ${SEQ[0]}..${SEQ[N-1]})"
SPLIT_TAKEN=1   # (SITE_SPLIT=claim: claimed, so a failure from here gives the files back, split_claim_exit)
START=$("${G[@]}" rev-parse refs/batch/main)
[[ $SPLIT != work && $SPLIT != land ]] || START=$SPLIT_START   # (the main the claim job claimed on, as every decision of it)
results() {  # the report: landed / defer / rejected / fault for every file (not reported in a wave already); $1 "wave":
  # only the files landed or rejected so far
  local i out=""
  for (( i = 0; i < N; i++ )); do
    [[ -z ${REPORTED[$i]:-} ]] || continue
    if [[ ${1:-} == wave ]]; then
      [[ -n ${LANDED_AT[$i]:-} || ${VERDICT[$i]} == rejected ]] || continue
    elif [[ ${1:-} == decided ]]; then   # (SITE_SPLIT=claim, before the handoff: rejected or deferred here, nothing waiting)
      [[ ( -z ${LANDED_AT[$i]:-} && -z ${WAIT[$i]:-} && ( ${VERDICT[$i]} == rejected || ${VERDICT[$i]} == defer ) ) || -n ${EARLY_LANDED[$i]:-} ]] || continue
    fi
    if [[ -n ${LANDED_AT[$i]:-} ]]; then out+=$(jq -nc --argjson s "${SEQ[$i]}" --arg c "${LANDED_AT[$i]}" '{seq: $s, outcome: "landed", sha: $c}')
    elif [[ ${VERDICT[$i]} == defer ]]; then
      out+=$(jq -nc --argjson s "${SEQ[$i]}" --arg r "${REASON[$i]}" --arg t "$(date -u -d "@${RETRY[$i]:-$(( $(date +%s) + 7200 ))}" +%Y-%m-%dT%H:%M:%SZ)" \
        --arg k "${KEEP[$i]:-}" --arg w "${SLOWREP[$i]:-}" --arg f "${RUNREP[$i]:-}" --arg p "${PASSED[$i]:-}" --arg nl "$(needs_lean "$i" && echo 1)" \
        '{seq: $s, outcome: "defer", reason: $r, retryAt: $t} + (if $k == "" then {} else {keep: $k} end) + (if $w == "" then {} else {slow: true} end)
         + (if $f == "" then {} else {runnerFault: true} end) + (if $p == "" then {} else {slowPassed: true} end)
         + (if $nl == "" then {} else {needsLocal: true} end)')
    elif [[ ${VERDICT[$i]} == rejected ]]; then out+=$(jq -nc --argjson s "${SEQ[$i]}" --arg r "${REASON[$i]}" '{seq: $s, outcome: "rejected", reason: $r}')
    else out+=$(jq -nc --argjson s "${SEQ[$i]}" --arg r "${REASON[$i]:-not landed this time}" '{seq: $s, outcome: "fault", reason: $r}'); fi
    out+=$'\n'
  done
  jq -sc '.' <<< "$out"
}
report() {
  local ans r
  r=$(results); [[ $r != "[]" ]] || return 0   # (remote: every file reported in a wave already)
  ans=$(queue_api "$(jq -nc --arg c "$CLAIM" --argjson r "$r" '{action: "report", claim: $c, results: $r}')") ||
    die "could not report the outcomes (the claim returns to the queue in an hour; landed files are recognised on main by their Receipt line)"
  REPORT_SENT=1
  jq -e '[.results[] | select(.ok != true)] | length == 0' <<< "$ans" > /dev/null || log "some outcomes were not recorded: $(jq -c '[.results[] | select(.ok != true) | .seq]' <<< "$ans")"
}
report_wave() {  # (remote waves) the files landed or rejected so far, reported now: only a row the site acknowledged
  # (ok: true) is marked reported; any other (ok: false, missing from its answer, the report failed) is sent again by the
  # next wave or the last report
  local r ans s k
  r=$(results wave); [[ $r != "[]" ]] || return 0
  if ! ans=$(queue_api "$(jq -nc --arg c "$CLAIM" --argjson r "$r" '{action: "report", claim: $c, results: $r}')"); then
    log "wave: the report failed (the next report has these files)"; return 0
  fi
  while read -r s; do for (( k = 0; k < N; k++ )); do [[ ${SEQ[$k]} == "$s" ]] && REPORTED[$k]=1; done; done < <(
    jq -r --argjson sent "$r" '[$sent[].seq] as $q | .results[]? | select(.ok == true) | .seq | select(. as $s | $q | index($s))' <<< "$ans" 2>/dev/null)
  log "wave: reported $(jq length <<< "$r") decided files"
  s=$(jq -c --argjson sent "$r" '([.results[]? | select(.ok == true) | .seq]) as $ok | [$sent[].seq | select(. as $q | $ok | index($q) | not)]' <<< "$ans" 2>/dev/null)
  [[ -z $s || $s == "[]" ]] || log "some outcomes were not recorded (the next report sends them again): $s"
}
declare -a LANDED_AT=()

# (SITE_SPLIT=work and land: everything from here to the checks is the claim job's, made on a GitHub-hosted runner, and
# read back from claim.json below: split_restore)
if [[ $SPLIT != work && $SPLIT != land ]]; then
# --- landed earlier (a report lost, or a lapsed claim's push): its commit on main names the receipt -------------------
# One scan of main's history (all of it: see "receipt numbers" below); the commit must name this very receipt and hold
# its bytes at its path (same_receipt, below). Its status (a new file, or a shorter proof replacing one) comes from that commit, whatever main holds there now. Only
# this job's own landings count: a "[site] N files (claim c...)" commit with one parent, authored and committed by the
# job's identity. A Receipt: line anywhere else (a pull request's message, a merge) is not believed: it would credit
# a file a second time, or for someone else. And that identity is not proof enough (the merger commits as
# github-actions[bot] too, a pull request's title in the message): the claim the commit names must be one that held
# the receipt, as the site recorded it (the claim's answer, "claims"). A receipt the site lists no claims for is never
# taken as landed earlier: on main already, it is rejected as such.
"${G[@]}" log --first-parent --format='%H%x09%P%x09%an%x09%ae%x09%cn%x09%ce%x09%s' -E --grep='^Receipt: [0-9]+ ' "$START" -- 2>/dev/null |
  awk -F'\t' -v n="$BOT_NAME" -v e="$BOT_EMAIL" \
    '$2 ~ /^[0-9a-f]+$/ && length($2) == 40 && $3 == n && $4 == e && $5 == n && $6 == e &&
     $7 ~ /^\[site\] [0-9]+ files \(claim c[0-9]+\)$/ { cl = $7; sub(/^.*\(claim /, "", cl); sub(/\)$/, "", cl); print "@" $1 " " cl }' > "$BC/site-commits" || true
: > "$BC/landed-receipts"   # "<seq> <path> <handle> <entry hash, or - on an older line> <commit> <claim it names>"
while read -r line cl; do
  c=${line#@}
  "${G[@]}" log -1 --format=%B "$c" |
    awk -v c="$c" -v cl="$cl" '/^Receipt: [0-9]+ [^ ]+ [^ ]+/ { print $2, $3, $4, ($5 ~ /^[0-9a-f]{64}$/ ? $5 : "-"), c, cl }' >> "$BC/landed-receipts"
done < "$BC/site-commits"
# same_receipt <index> <path> <handle> <entry hash or -> <commit>: whether a landing's Receipt: line under this file's
# number is this very receipt. Its entry hash (the receipt's identity: its number, time, author, file and the hash of
# the receipt before) when both sides have one; else (a line from before the hashes, or a site that does not send them)
# the path, the author and the bytes at that path in that commit.
same_receipt() {
  local i=$1 lp=$2 lh=$3 lx=$4 lc=$5
  [[ $lp == "${PATHS[$i]}" && $("${G[@]}" rev-parse -q --verify "$lc:$lp" 2>/dev/null) == "${BLOB[$i]}" ]] || return 1
  if [[ $lx != - && -n ${ENTRY[$i]} ]]; then [[ $lx == "${ENTRY[$i]}" ]]; else [[ ${lh,,} == "${HANDLE[$i],,}" ]]; fi
}
# Receipt numbers: a number that already landed on main must be the same receipt (above). The site assigns them in its
# database; restored to an earlier state (D1 Time Travel), it would hand the numbers since out again, to other files or
# to another author of the same file. Then nothing lands, nothing is reported (the claim lapses; every run stops here)
# until the site's log is put right (docs/site-submissions.md): landing would put two files under one receipt's link,
# and recognising the old landing as this receipt's would credit its author for someone else's file.
reused=""
for (( i = 0; i < N; i++ )); do
  while read -r _ lp lh lx lc _; do
    same_receipt "$i" "$lp" "$lh" "$lx" "$lc" || reused+="receipt ${SEQ[$i]} (${PATHS[$i]}, ${HANDLE[$i]}) landed on main as $lp by $lh in $lc; "
  done < <(awk -v s="${SEQ[$i]}" '$1 == s' "$BC/landed-receipts")
done
if [[ -n $reused ]]; then
  # (nothing is reported then, not even a give-back: the record for the claim job's give-back goes first)
  [[ $SPLIT != claim || -z ${SITE_SPLIT_ACQUIRED:-} ]] || rm -f -- "$SITE_SPLIT_ACQUIRED"
  die "the site's receipt numbers are reused (its database restored?): ${reused}nothing lands until it is put right" 5
fi
for (( i = 0; i < N; i++ )); do
  [[ -z ${VERDICT[$i]} ]] || continue
  # (the first landing that is this very receipt, from a claim that held it)
  c="" named=""
  while read -r _ lp lh lx lc lcl; do
    same_receipt "$i" "$lp" "$lh" "$lx" "$lc" || continue
    named=1
    if [[ -n $lcl && " ${CLAIMS[$i]} " == *" $lcl "* ]]; then c=$lc; break; fi
  done < <(awk -v s="${SEQ[$i]}" '$1 == s' "$BC/landed-receipts")
  if ! [[ $c =~ ^[0-9a-f]{40}$ ]]; then
    [[ -z $named ]] || log "receipt ${SEQ[$i]}: a commit on main names it, but not from a claim that held it: not taken as landed"
    continue
  fi
  LANDED_AT[$i]=$c; VERDICT[$i]=accepted; REASON[$i]="landed earlier"; KIND[$i]=${PATHS[$i]%%/*}
  on_tree "$c^1" "${PATHS[$i]}"; case $? in 0) STATUS[$i]=M ;; 1) STATUS[$i]=A ;; *) STATUS[$i]=U ;; esac   # U: credited later (owed)
done
SPLIT_SCANNED=1   # (SITE_SPLIT=claim: main's landings of these receipts known from here: split_claim_exit)
# (SITE_SPLIT=claim: the receipts landed earlier, added to the record for the give-back: a claim job stopped before its
# outputs never defers one, split_release)
if [[ $SPLIT == claim && -n ${SITE_SPLIT_ACQUIRED:-} && -s $SITE_SPLIT_ACQUIRED ]]; then
  acq_ld=""; for (( i = 0; i < N; i++ )); do [[ -z ${LANDED_AT[$i]:-} ]] || acq_ld+="${acq_ld:+ }${SEQ[$i]}"; done
  [[ -z $acq_ld ]] || printf 'landed=%s\n' "$acq_ld" >> "$SITE_SPLIT_ACQUIRED" || log "the claim's record for its give-back: the landed receipts could not be added"
fi

# --- before the checks: on main already, the same path twice, filed early, filing order ------------------------------
# reached_main <path>: when <path> first reached main (as of START), from main's own history: the time of the
# first-parent commit that added it (a merge's or a landing's time on main, not a contributor's commit date). 0 and the
# epoch and that commit; 2 when that cannot be known (no history, or a shallow history that may begin after it was added).
# A file under statements/ or reductions/ (every prerequisite: tools/batch_lib.sh prerequisite_of) is looked up in ONE
# scan of main's first-parent history for every file added there (added_index), not one scan per file: on main's ~90,000
# first-parent commits each scan took ~16 s, so a claim with many new proofs spent most of its time here, before its
# filing-order checks, even when every file was then deferred (4 Dec). Same answer: the oldest first-parent commit
# that added the file. Any other path, or an index that cannot be built: one scan of that file, as before.
# (added_index: above, with the site's index of main, which reads the same index)
reached_main() {
  local line c t shallow idx
  if [[ $1 == statements/* || $1 == reductions/* ]] && idx=$(added_index); then
    line=$(awk -F'\t' -v p="$1" '$1 == p { print $2 " " $3; exit }' "$idx") || return 2
  else
    line=$("${G[@]}" log --first-parent --no-renames --diff-filter=A --format='%H %ct' "$START" -- "$1" 2>/dev/null | tail -1) || return 2
  fi
  read -r c t <<< "$line"
  [[ $c =~ ^[0-9a-f]{40}$ && $t =~ ^[0-9]+$ ]] || return 2
  shallow=$("${G[@]}" rev-parse --git-path shallow)
  [[ $shallow == /* ]] || shallow="$WS/$shallow"
  if [[ -f $shallow ]] && grep -qx "$c" "$shallow"; then return 2; fi   # where the history begins: maybe earlier than that
  printf '%s %s\n' "$t" "$c"
}
for (( i = 0; i < N; i++ )); do
  [[ -z ${VERDICT[$i]} ]] || continue
  p=${PATHS[$i]}
  if [[ ! $p =~ $SUB_RE ]]; then VERDICT[$i]=rejected; REASON[$i]="not a submission path"; continue; fi
  KIND[$i]=${p%%/*}
  for (( j = 0; j < i; j++ )); do
    if [[ ${PATHS[$j]} == "$p" ]]; then VERDICT[$i]=rejected; REASON[$i]="an earlier receipt (${SEQ[$j]}) has this file"; continue 2; fi
  done
  if on=$("${G[@]}" rev-parse -q --verify "$START:$p" 2>/dev/null); then
    if [[ $on == "${BLOB[$i]}" ]]; then VERDICT[$i]=rejected; REASON[$i]="already on main"; continue; fi
    if [[ $p != proofs/* ]]; then VERDICT[$i]=rejected; REASON[$i]="already on main (a different version)"; continue; fi
    STATUS[$i]=M   # a shorter version of a proof on main: the checker applies the shortest-proof rule
  fi
  # Filed early (the owner's rule for pull requests, tools/verdict_one.sh): a new proof received before its statement
  # or reduction was on main is rejected, unless that prerequisite came in the same submission (a proof travels with its
  # statement), whether in this claim or landed from an earlier one (the statement landed while the proof waited: the
  # landing commit's Receipt: line names one of the submission's receipts, the claim's "group"). Sent again now, it is
  # a new receipt, received after its prerequisite, behind those who waited for it.
  if [[ $p == proofs/* && ${STATUS[$i]} == A ]] && pre=$(prerequisite_of "$p"); then
    same=0; other=0
    for (( j = 0; j < N; j++ )); do
      [[ ${PATHS[$j]} == "$pre" ]] || continue
      if [[ -n ${SUBM[$j]} && ${SUBM[$j]} == "${SUBM[$i]}" ]]; then same=1; else other=1; fi
    done
    if (( ! same )); then
      on_tree "$START" "$pre"; ot=$?
      if (( ot == 2 )); then keep_place "$i" "whether $pre is on main could not be read (filing order)"; continue; fi
      if (( ot == 0 )); then
        tc=$(reached_main "$pre"); rc=$?
        if (( rc == 2 )); then keep_place "$i" "when $pre reached main could not be read (filing order)"; continue; fi
        read -r t c <<< "$tc"
        if (( rc == 0 && t > AT[i] )); then
          s=$(awk -v p="$pre" -v c="$c" '$2 == p && $5 == c { print $1; exit }' "$BC/landed-receipts")
          if [[ ! ( $s =~ ^[0-9]+$ && ${GROUP[$i]} == *" $s "* ) ]]; then
            VERDICT[$i]=rejected; REASON[$i]="filed early: received before its prerequisite $pre was on main; send it again now that it is"; continue
          fi
        fi
      elif (( other )); then   # its prerequisite in this claim, from another submission: on main only with this commit
        VERDICT[$i]=rejected; REASON[$i]="filed early: received before its prerequisite $pre was on main (it came in another submission); send it again once it is"; continue
      fi
    fi
  fi
done
# Filing order: an earlier open pull request or batch from another author, opened before this file was received, goes
# first. Batches: the map of every open batch's files; single pull requests: the site's list, which must be ORDER_MARGIN
# newer than the receipt (the claim only gives such receipts; checked again here). Unreadable: everything waits.
rm -f "$BC/open-paths.missing" "$BC/open-paths.nohead" "$BC/open-paths.partial"
# The list of open batches: the loop's list of this pass (SITE_OPEN_QUEUE, from tools/batch_pr.sh or tools/site_lane.sh)
# when under 2 hours old, else the list every job shares (tools/batch_lib.sh shared_open_batches). Only the receipts
# received before that list began are checked (every batch opened before such a receipt is on it; one closed since only
# holds more); the others wait for the next list.
latest=0; for (( i = 0; i < N; i++ )); do [[ -n ${VERDICT[$i]} ]] || (( AT[i] <= latest )) || latest=${AT[i]}; done
OPEN_FROM_LOOP=0   # (open_listed: 1 when the list is the loop's list of this pass)
open_listed() {
  local i late=0 at from skew
  if [[ -n ${SITE_OPEN_QUEUE:-} && -r ${SITE_OPEN_QUEUE:-} && ${SITE_OPEN_QUEUE_AT:-x} =~ ^[0-9]+$ ]] &&
     (( $(date +%s) - SITE_OPEN_QUEUE_AT < 7200 && SITE_OPEN_QUEUE_AT <= $(date +%s) + 60 )) &&
     cp -f "$SITE_OPEN_QUEUE" "$BC/open-queue"; then
    [[ -f $SITE_OPEN_QUEUE.paths ]] && cp -f "$SITE_OPEN_QUEUE.paths" "$BC/open-queue.paths"
    at=$SITE_OPEN_QUEUE_AT; from="the loop's list"; OPEN_FROM_LOOP=1
  else
    # none handed over: the list every job shares (tools/batch_lib.sh shared_open_batches: listed by one job for all;
    # each claim listing ~8,000 batches itself was refused by GitHub's search limits, 7 Dec), once more after
    # SITE_LIST_RETRY_SECONDS (60) if it could not be had
    # (a claim waits for a list at most SITE_LIST_SHARE_WAIT, 120 s: it has receipts leased and a deadline)
    if ! BATCH_LIST_SHARE_WAIT=${SITE_LIST_SHARE_WAIT:-120} shared_open_batches "$BC/open-queue"; then
      log "the open batches could not be listed: again in ${SITE_LIST_RETRY_SECONDS:-60} s"; sleep "${SITE_LIST_RETRY_SECONDS:-60}"
      BATCH_LIST_SHARE_WAIT=${SITE_LIST_SHARE_WAIT:-120} shared_open_batches "$BC/open-queue" || return 1
    fi
    at=$OPEN_LIST_AT; from="the shared list"
    (( OPEN_LIST_LOCAL )) && from="listed here"
  fi
  # a receipt received after the list began waits for the next list (a batch opened between the two may not be on
  # it), and is not listed again here: six shards listing ~3,400 batches at once exhaust GitHub's search limit, and a
  # claim with one new receipt then waited whole (3 Dec). With SITE_LIST_SKEW_SECONDS (60) to spare: the list's time
  # is the lister's clock, the receipt's the site's
  skew=${SITE_LIST_SKEW_SECONDS:-60}; [[ $skew =~ ^[0-9]{1,4}$ ]] || skew=60; skew=$(( 10#$skew ))
  [[ $from == "listed here" ]] && skew=0   # (begun just now, after every receipt of this claim)
  if (( at - skew < latest )); then
    for (( i = 0; i < N; i++ )); do
      [[ -z ${VERDICT[$i]} ]] && (( AT[i] > at - skew )) || continue
      keep_place "$i" "received after the open batches were last listed (filing order): tried again after the next list"; late=$(( late + 1 ))
    done
  fi
  log "the open batches: $from from $(date -u -d "@$at" +%H:%M:%S) ($(wc -l < "$BC/open-queue") batches; $late receipts received since wait for the next)"; return 0
}
# (the batches that may hold this claim's files are read first: tools/batch_lib.sh build_open_paths, $3)
for (( i = 0; i < N; i++ )); do [[ -n ${VERDICT[$i]} ]] || printf '%s\n' "${PATHS[$i]}"; done | sort -u > "$BC/needed-paths"
# The loop's own map of this pass (tools/batch_pr.sh: BATCH_OPEN_PATHS, built from the same list, SITE_OPEN_QUEUE, at
# BATCH_OPEN_PATHS_AT) is used as it is when it is whole (no .partial: every head read) and at most SITE_MAP_REUSE_SECONDS
# old (default 0: never, built again here as before). Off by default: the loop's map does not see a head pushed again
# since it was read (a file added to an earlier open batch), which a map built here would. A partial map is always built
# again, with this claim's batches first.
reuse_open_paths() {
  local max=${SITE_MAP_REUSE_SECONDS:-0} m=${BATCH_OPEN_PATHS:-} at=${BATCH_OPEN_PATHS_AT:-0} x
  [[ $max =~ ^[0-9]{1,6}$ ]] || max=0
  (( 10#$max > 0 )) && (( OPEN_FROM_LOOP )) && [[ $at =~ ^[0-9]+$ && -n $m && $m != unavailable ]] || return 1
  (( at > 0 && $(date +%s) - at <= 10#$max && at <= $(date +%s) + 60 )) || return 1
  [[ -f $m && -r $m && -f $m.missing && -f $m.nohead && ! -e $m.partial ]] || return 1
  for x in "" .missing .nohead; do cp -f "$m$x" "$BC/open-paths$x" || return 1; done
  rm -f "$BC/open-paths.partial"
  log "the open batches' files: the loop's map from $(date -u -d "@$at" +%H:%M:%S), whole (not read again)"
}
open_listed && { reuse_open_paths || build_open_paths "$BC/open-queue" "$BC/open-paths" "$BC/needed-paths"; } || {
  for (( i = 0; i < N; i++ )); do [[ -n ${VERDICT[$i]} ]] || keep_place "$i" "the open batches could not be read (filing order)"; done
  report; die "cannot read the open batches (filing order): the claim's files return to the queue" 4
}
# a file behind an earlier open pull request or batch is tried again after SITE_ORDER_RETRY_SECONDS (7200): the same rule
# (that one goes first), only how often the claim asks again; the week's bound (block) is unchanged
order_retry=${SITE_ORDER_RETRY_SECONDS:-7200}; [[ $order_retry =~ ^[0-9]{1,6}$ ]] && (( 10#$order_retry >= 900 )) || order_retry=7200
order_retry=$(( 10#$order_retry ))
: > "$BC/earliest.tsv"
for h in $(for (( i = 0; i < N; i++ )); do [[ -z ${VERDICT[$i]} ]] && printf '%s\n' "${HANDLE[$i]}"; done | sort -fu); do
  q=""
  for (( i = 0; i < N; i++ )); do
    [[ -z ${VERDICT[$i]} && ${HANDLE[$i],,} == "${h,,}" ]] || continue
    q="${q:+$q,}$(jq -rn --arg p "${PATHS[$i]}" '$p | @uri')"
  done
  json=$(curl -sS -m 30 --fail "$SITE/api/pending?view=earliest&paths=$q&by=$(jq -rn --arg a "$h" '$a | @uri')" 2>/dev/null) || json=""
  as_of=$(jq -r '.asOf // empty' <<< "$json" 2>/dev/null); [[ -n $as_of ]] && as_of=$(date -u -d "$as_of" +%s 2>/dev/null) || as_of=0
  # listedFrom (when the merger says when its listing began): every pull request opened before then is listed
  from=$(jq -r '.listedFrom // empty' <<< "$json" 2>/dev/null); [[ -n $from ]] && from=$(date -u -d "$from" +%s 2>/dev/null) || from=0
  (( from <= as_of )) || from=0   # never later than the list itself: else the margin decides
  for (( i = 0; i < N; i++ )); do
    [[ -z ${VERDICT[$i]} && ${HANDLE[$i],,} == "${h,,}" ]] || continue
    if (( from > 0 )); then ready=$(( from >= AT[i] )); else ready=$(( as_of >= AT[i] + ${ORDER_MARGIN:-1800} )); fi
    if (( AT[i] == 0 || ! ready )); then REASON[$i]="the list of open pull requests is not yet newer than this file (filing order)"; WAIT[$i]=1; continue; fi
    e=$(jq -r --arg p "${PATHS[$i]}" '.earliest[$p] // empty | "\(.pr) \(.since)"' <<< "$json")
    if [[ -n $e ]]; then
      e_pr=${e%% *}; e_since=$(date -u -d "${e#* }" +%s 2>/dev/null || echo 0)
      if (( e_since > 0 && e_since <= AT[i] )); then   # (a tie, the same second: the pull request first, as the merger)
        block "$i" "an earlier open pull request from another author (#$e_pr) is waiting with this problem: it goes first" "$order_retry"; continue
      fi
    fi
    # (GitHub's opening times and the receipt's, both YYYY-MM-DDTHH:MM:SSZ, compare as text; a tie, the same second: the
    # batch first, as tools/batch_pr.sh decides it. AT_ISO is the receipt's time cut to whole seconds, so with "<" a
    # receipt at 12:00:00.400 and a batch opened at 12:00:00 would each go ahead, both thinking they were first)
    b_pr=$(awk -F'\t' -v p="${PATHS[$i]}" -v me="${HANDLE[$i],,}" -v at="${AT_ISO[$i]}" \
      '$1 == p && tolower($3) != me && $4 ~ /^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9:]{8}Z$/ && $4 <= at { print $2; exit }' "$BC/open-paths")
    if [[ $b_pr =~ ^[0-9]+$ ]]; then
      block "$i" "an earlier open batch from another author (#$b_pr) has this file: it goes first" "$order_retry"
    fi
  done
done
# Open batches the map does not cover (tools/batch_lib.sh build_open_paths): <map>.missing lists those with a head on
# GitHub that could not be read in time, <map>.nohead those that cannot land (no head on GitHub, or a head sharing no
# history with main) ("<number>" lines). Their files are unknown, so any of them may hold a receipt's file when it was
# opened (column 3 of open-queue, "<number> <author> <opened>") before the receipt was received, or in the same second
# (whole seconds compared with <=: a same-second opening counts as earlier, the batch first), by another author; an
# opening time that cannot be read counts as earlier.
# - .missing: such a batch can still land first, so the receipt waits (fail closed: kept in its place, tried again in
#   a quarter of an hour) until the map covers it. Bounded: a receipt received more than SITE_MISSING_HOLD_HOURS (120,
#   past the site's 96-hour keep limit) ago is no longer held by an unread batch (logged as an error: a batch that stays
#   unreadable for days needs a person), so a batch that never becomes readable cannot hold receipts forever; but never
#   while the map is partial (<map>.partial: heads left unfetched by the time budget or a failed fetch), when the batch
#   may only be unread for want of time. (The bound is on the receipt's wait, not on how long the batch has been
#   unread: the job keeps no state between runs.) SITE_MISSING_HOLD=0 makes the whole check a log line only.
#   Only the receipts it may hold: a batch whose description lists its files (open-queue.paths, list_open_batches)
#   holds only the receipts of the files it lists; one that lists none holds every receipt received after it was
#   opened (and is read first, build_open_paths). The list is the batch author's word: a file it leaves out can be
#   taken by a site copy while the batch is unread (the author's own loss), and one it lists without holding holds
#   that receipt only until the batch is read (the map, from its head, then decides).
# - .nohead: a batch that cannot land; the receipt goes ahead, and the case is logged ("would hold").
[[ -f $BC/open-queue.paths ]] || : > "$BC/open-queue.paths"   # none: every unread batch holds every later receipt
for kind in missing nohead; do
  [[ -s $BC/open-paths.$kind ]] || continue
  awk 'NR == FNR { if ($1 ~ /^[0-9]+$/) m[$1] = 1; next } ($1 in m) { print tolower($2) "\t" $3 "\t" $1 }' \
    "$BC/open-paths.$kind" "$BC/open-queue" > "$BC/open-$kind"
  for (( i = 0; i < N; i++ )); do
    [[ -z ${VERDICT[$i]} && -z ${WAIT[$i]:-} ]] || continue
    m_pr=$(awk -F'\t' -v me="${HANDLE[$i],,}" -v at="${AT_ISO[$i]}" -v p="${PATHS[$i]}" \
      'FILENAME == ARGV[1] { listed[$1] = 1; has[$1 SUBSEP $2] = 1; next }
       $1 != me && ($2 !~ /^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9:]{8}Z$/ || $2 <= at) && (!($3 in listed) || (($3, p) in has)) { print $3; exit }' \
      "$BC/open-queue.paths" "$BC/open-$kind")
    [[ -n $m_pr ]] || continue
    hold_hours=${SITE_MISSING_HOLD_HOURS:-120}; [[ $hold_hours =~ ^[0-9]+$ ]] || hold_hours=120; hold_hours=$(( 10#$hold_hours ))
    if [[ $kind == missing && ${SITE_MISSING_HOLD:-1} != 0 && ! -e $BC/open-paths.partial ]] && (( $(date +%s) - AT[i] > hold_hours * 3600 )); then
      log "error: receipt ${SEQ[$i]} (${PATHS[$i]}) has waited over ${hold_hours} h; batch #$m_pr is still not read: no longer held by it (would hold)"
    elif [[ $kind == missing && ${SITE_MISSING_HOLD:-1} != 0 ]]; then
      REASON[$i]="an open batch from another author opened before this file was received (#$m_pr) could not be read yet (filing order)"; WAIT[$i]=1
    elif [[ $kind == missing ]]; then
      log "would hold: ${SEQ[$i]} ${PATHS[$i]} behind batch #$m_pr (not read in time)"
    else
      log "would hold: ${SEQ[$i]} ${PATHS[$i]} behind batch #$m_pr (head missing or unrelated to main: it cannot land)"
    fi
  done
done

fi   # (SITE_SPLIT=work and land: the rules above are the claim job's)

# a file whose statement or reduction in this claim waits (deferred, waiting, or faulted), waits with it; whole chains,
# until nothing changes (also before each check phase, below)
defer_dependents() {
  local pass i j pre moved
  for (( pass = 0; pass < N; pass++ )); do
    moved=0
    for (( i = 0; i < N; i++ )); do
      [[ -z ${VERDICT[$i]} && -z ${WAIT[$i]:-} ]] || continue
      pre=$(prerequisite_of "${PATHS[$i]}") || continue
      for (( j = 0; j < N; j++ )); do
        if [[ ${PATHS[$j]} == "$pre" && ( ${VERDICT[$j]} == defer || ${VERDICT[$j]} == fault || -n ${WAIT[$j]:-} ) ]]; then
          VERDICT[$i]=defer; REASON[$i]="its $pre waits"; RETRY[$i]=${RETRY[$j]:-$(( $(date +%s) + 900 ))}; moved=1
        fi
      done
    done
    (( moved )) || break
  done
}
defer_dependents
[[ $SPLIT != work && $SPLIT != land ]] || split_restore

# --- checks, one phase per kind (as tools/batch_pr.sh) ---------------------------------------------------------------
with_files() {  # a tree of commit $1 plus the files whose indexes follow
  local base=$1; shift
  local idx tree
  idx=$(mktemp "$BC/index.XXXXXX") || return 1
  GIT_INDEX_FILE=$idx "${G[@]}" read-tree "$base" || { rm -f "$idx"; return 1; }
  for i in "$@"; do
    GIT_INDEX_FILE=$idx "${G[@]}" update-index --add --cacheinfo "100644,${BLOB[$i]},${PATHS[$i]}" || { rm -f "$idx"; return 1; }
  done
  tree=$(GIT_INDEX_FILE=$idx "${G[@]}" write-tree) || { rm -f "$idx"; return 1; }
  rm -f "$idx"; printf '%s\n' "$tree"
}
check_one() {  # $1 index, $2 phase tip, $3 "alone" (the runner runs it alone: CHECK_MEM_ALONE); writes $BC/v.<index>.json
  local i=$1 tip=$2 tree commit out mem=${CHECK_MEM:-}
  # (SITE_NO_LOCAL_LEAN=1: never reached, run_phases gives every file back; should it be, no Lean here, ever)
  (( ! NOLOCAL )) || die "SITE_NO_LOCAL_LEAN=1 ($nl_src): a check here was about to run (${PATHS[$i]}): stopped, nothing compiled"
  [[ ${3:-} == alone ]] && mem=$(alone_mem)
  rm -f "$BC/check.$i.log"   # (log_times: this check's line or none)
  tree=$(with_files "$tip" "$i") &&
    commit=$("${G[@]}" -c user.name=batch -c user.email=batch@localhost commit-tree "$tree" -p "$tip" -m "site receipt ${SEQ[$i]}: ${PATHS[$i]}") ||
    { echo '{"verdict":"fault","reason":"could not build the check commit"}' > "$BC/v.$i.json"; return; }
  out=$(BC="$BC" WS="$WS" CHECK_MEM="$mem" bash "$CHECK" commit "$BC/w.$i" "${SEQ[$i]}" "$commit" 2> "$BC/check.$i.log" | tail -n 1)
  [[ -n $out ]] || out='{"verdict":"fault","reason":"the checker printed no verdict"}'
  printf '%s\n' "$out" > "$BC/v.$i.json"; rm -rf "$BC/w.$i"
}
# What a file's check cost, next to its verdict: the `check times:` line its checker printed on standard error
# (tools/batch_check.sh check_times: wall, CPU, peak memory and tools/check.sh's phases), when the file was compiled.
# A file checked again alone has two: the first check's, logged before it is overwritten, and the second's.
log_times() {  # $1 index
  local t; t=$(grep -a '^check times: ' "$BC/check.$1.log" 2>/dev/null | tail -n 1)
  [[ -z $t ]] || log "${PATHS[$1]} (receipt ${SEQ[$1]}) times: ${t#check times: }"
}
# Second tries. A check that ran over its time limit (tools/check.sh stops Lean at 30 minutes: "timeout: ", its own
# words, matched from their start, so no file name or Lean message can match) may have lost to its neighbour on the
# runner, so it gets ONE more check, in a LATER claim: a phase already waits for its slowest check, and checking it again
# here, alone, after the phase (as before) held every other file of the claim for up to another 30 minutes. The file
# goes back to the queue ("defer", keeping its receipt and its place: the next claim takes it) with "slow": the site
# counts it (sub_slow, lib/submitstore.ts; never overwritten by a later deferral's reason) and gives the count back in
# the claim's answer ("slow"). A runner failure (no verdict at all, below) goes back too, without spending an attempt,
# at most SITE_RUNNER_FAULTS (3) times ("runnerFault", counted as "runnerFaults"). Any other fault (out of memory
# included) is reported as a fault: the site puts it back and rejects it at MAX_ATTEMPTS faults ("attempts" in the
# claim's answer, SITE_MAX_ATTEMPTS). A file that then passes but goes back for another reason clears both counts
# ("slowPassed"), so the 3 runner failures are per stretch without a pass, not for life.
# A file that is owed a check alone (a second try: slow >= 1; or its last attempt: attempts >= MAX_ATTEMPTS, so a fault
# from sharing the runner never ends a file that was not checked alone) is checked ALONE, before the rest of its phase,
# and that verdict stands (a second timeout is rejected, saying so). ONE such check per claim, so no claim stalls twice:
# the oldest receipt owed one, or the deepest prerequisite in this claim, up its chain, that is owed one too (manifests
# are sorted by path: a proof's receipt comes before its statement's); every other file owed one goes back, uncounted,
# for a later claim.
# A site that does not send "slow", "attempts" and "runnerFaults" for every file (an older Worker), or SITE_SECOND_TRY=0: a fault or a
# resource failure is checked again alone in this claim, as before.
second_try_ok=0
(( N > 0 )) && [[ ${SITE_SECOND_TRY:-1} != 0 ]] && second_try_ok=1
for (( i = 0; i < N; i++ )); do [[ ${SLOW[$i]} =~ ^[0-9]{1,6}$ && ${ATTEMPTS[$i]} =~ ^[0-9]{1,6}$ && ${RUNF[$i]} =~ ^[0-9]{1,6}$ ]] || second_try_ok=0; done
runner_max=${SITE_RUNNER_FAULTS:-3}; [[ $runner_max =~ ^[0-9]{1,2}$ ]] || runner_max=3; runner_max=$(( 10#$runner_max ))
max_attempts=${SITE_MAX_ATTEMPTS:-5}; [[ $max_attempts =~ ^[1-9][0-9]?$ ]] || max_attempts=5   # lib/submitstore.ts MAX_ATTEMPTS
second_retry=${SITE_SECOND_TRY_SECONDS:-600}; [[ $second_retry =~ ^[0-9]{1,6}$ ]] || second_retry=600
second_retry=$(( 10#$second_retry < 60 ? 60 : 10#$second_retry ))
retry_worthy() {  # $1 index (an older site): a fault, a timeout or a resource failure, checked once more alone
  jq -e '.verdict == "fault" or ((.reason // "") | test("timed? ?out|time limit|memory|resources|killed"; "i"))' "$BC/v.$1.json" >/dev/null 2>&1
}
# (a bare "no verdict (exit 124)" is not taken for a timeout: on the site lane most of them came after about two
# minutes, far from any limit (Dec 4-5 logs), so it is a runner failure (below). Many of those were the memory cap's
# kill, reported as 124 before the scope's OOMPolicy=kill (tools/batch_check.sh); they now say "out of memory", which
# is not a timeout either: a fault, so the site's MAX_ATTEMPTS, not this rule, decides it, and its last attempt is
# checked alone, at CHECK_MEM_ALONE)
timed_out() { jq -e 'select(.verdict == "rejected" or .verdict == "fault") | (.reason // "") | startswith("timeout: ")' "$BC/v.$1.json" > /dev/null 2>&1; }
# A runner failure: the checker gave no verdict at all ("checker produced no verdict (exit N)", tools/batch_check.sh;
# "the checker printed no verdict"), whole reason, nothing of the file's in it. On the site lane most came after about two
# minutes, far from any limit (Dec 4-5 logs: 73 of 87 re-checks; many of those were memory-cap kills, which now say
# "out of memory" and are not runner failures), so they are taken as not the file's doing: such a file goes
# back to the queue without spending an attempt (runnerFault, counted in sub_slow.f), at most SITE_RUNNER_FAULTS (3)
# times; after that, a fault as any other (the site's MAX_ATTEMPTS, the last checked alone).
runner_failed() { jq -e '.verdict == "fault" and ((.reason // "") | test("^(checker produced no verdict \\(exit [0-9]{1,3}\\)|the checker printed no verdict)$"))' "$BC/v.$1.json" > /dev/null 2>&1; }
alone_due() { (( second_try_ok && ( SLOW[$1] > 0 || ATTEMPTS[$1] >= max_attempts ) )); }
TIP=$START; declare -A LATE=(); checked=0
# (a function, run after the landing's definitions below: on the remote path, after remote_checks, on what is left to
# check here; else on every file, as before)
run_phases() {
if (( NOLOCAL )); then   # (no Lean here: the checks here never start; whatever is left undecided goes back for a
  # hosted runner, never checked: an exit here instead would leave the claim to lapse, its files neither checked nor back)
  log "SITE_NO_LOCAL_LEAN=1 ($nl_src): the checks here do not start"
  for (( i = 0; i < N; i++ )); do
    [[ -z ${VERDICT[$i]} && -z ${WAIT[$i]:-} ]] && needs_hosted "$i" "${LOCALWHY[$i]:-not decided by the checking server}"
  done
  defer_dependents
  return 0
fi
alone_turn=""
if (( second_try_ok )); then
  for (( i = 0; i < N; i++ )); do
    [[ -z ${VERDICT[$i]} && -z ${WAIT[$i]:-} ]] && alone_due "$i" || continue
    if [[ -z $alone_turn ]] || (( SEQ[i] < SEQ[alone_turn] )); then alone_turn=$i; fi
  done
  # then up its chain of prerequisites in this claim not decided yet (a statement, its reductions), past those that are
  # not owed a check alone: the deepest one that is owed one takes the turn (it must be checked before the others can)
  cur=$alone_turn
  for (( hop = 0; hop < N && ${#cur}; hop++ )); do
    pre=$(prerequisite_of "${PATHS[$cur]}") || break
    j=""; for (( k = 0; k < N; k++ )); do [[ ${PATHS[$k]} == "$pre" ]] && { j=$k; break; }; done
    [[ -n $j && -z ${VERDICT[$j]} && -z ${WAIT[$j]:-} ]] || break
    cur=$j
    alone_due "$cur" && alone_turn=$cur
  done
fi
if (( REMOTE )); then   # (the files accepted so far are on the tip the files left to check here are checked on)
  # (not a file an earlier run landed: on START already, or replaced on main since)
  acc=(); for (( i = 0; i < N; i++ )); do
    [[ ${VERDICT[$i]} == accepted ]] || continue
    [[ -n ${LANDED_AT[$i]:-} ]] && "${G[@]}" merge-base --is-ancestor "${LANDED_AT[$i]}" "$START" 2>/dev/null && continue
    acc+=("$i")
  done
  if (( ${#acc[@]} )); then
    tree=$(with_files "$START" "${acc[@]}") &&
      TIP=$("${G[@]}" -c user.name=batch -c user.email=batch@localhost commit-tree "$tree" -p "$START" -m "site claim: checking server") || die "cannot build the remote tip"
  fi
fi
# The files that must be checked here (a check alone owed; SITE_RUNNER_FAULTS runner failures: the checking server
# never gets them, and on the remote path the time kept for the checks here, SITE_CHECK_MAX, is kept for them) and
# their chain of prerequisites in this claim go first, in a pass of their own (statements, reductions, proofs), before
# any other file checked here: so no other check spends that time first. Then the rest, as before.
declare -A FIRST=(); rest=0
if (( second_try_ok )); then
  for (( i = 0; i < N; i++ )); do
    [[ -z ${VERDICT[$i]} && -z ${WAIT[$i]:-} ]] || continue
    if ! alone_due "$i" && (( RUNF[i] < runner_max )); then continue; fi
    cur=$i; FIRST[$cur]=1
    for (( hop = 0; hop < N; hop++ )); do
      pre=$(prerequisite_of "${PATHS[$cur]}") || break
      j=""; for (( k = 0; k < N; k++ )); do [[ ${PATHS[$k]} == "$pre" ]] && { j=$k; break; }; done
      [[ -n $j && -z ${VERDICT[$j]} && -z ${WAIT[$j]:-} && -z ${FIRST[$j]:-} ]] || break
      cur=$j; FIRST[$cur]=1
    done
  done
  for (( i = 0; i < N; i++ )); do [[ -z ${VERDICT[$i]} && -z ${WAIT[$i]:-} && -z ${FIRST[$i]:-} ]] && rest=1; done
fi
passes=(all); (( ${#FIRST[@]} && rest )) && { passes=(first all); log "first the ${#FIRST[@]} files that must be checked here and their prerequisites, then the rest"; }
for pass in "${passes[@]}"; do
for kind in statements reductions proofs; do
  # (a file whose statement or reduction in this claim went back to the queue, or faulted, goes back with it: checked
  # now, on a tip without it, a proof would be rejected for a missing prerequisite)
  defer_dependents
  todo=()
  for (( i = 0; i < N; i++ )); do
    [[ ${KIND[$i]} == "$kind" && -z ${VERDICT[$i]} && -z ${WAIT[$i]:-} ]] && [[ $pass == all || -n ${FIRST[$i]:-} ]] && todo+=("$i")
  done
  (( ${#todo[@]} )) || continue
  checked=1
  "${G[@]}" checkout -q -f --detach "$TIP" || die "cannot check out $TIP in $WS"
  log "$kind: ${#todo[@]} files on $TIP"
  for i in "${todo[@]}"; do   # the claim's one check alone, first; any other file owed one goes back for a later claim
    alone_due "$i" || continue
    if [[ $i != "$alone_turn" ]]; then keep_place "$i" "waits for a batch where it can be checked alone" "$second_retry"; continue; fi
    if ! time_left "$check_max"; then LATE[$i]=1; continue; fi
    log "${PATHS[$i]}: checked alone (slow ${SLOW[$i]}, attempt ${ATTEMPTS[$i]})"; check_one "$i" "$TIP" alone
  done
  defer_dependents   # (a file of this phase whose prerequisite just went back waits with it)
  running=0
  for i in "${todo[@]}"; do
    [[ -z ${VERDICT[$i]} ]] || continue
    alone_due "$i" && continue
    if ! time_left "$check_max"; then LATE[$i]=1; continue; fi   # it could not end before the deadline: not started
    check_one "$i" "$TIP" &
    running=$(( running + 1 )); if (( running >= LANES )); then wait -n; running=$(( running - 1 )); fi
  done
  wait
  if (( ! second_try_ok )); then
    for i in "${todo[@]}"; do   # (an older site: a fault or a resource failure checked once more here, alone)
      [[ -z ${LATE[$i]:-} ]] && time_left "$check_max" || continue
      if retry_worthy "$i"; then log_times "$i"; log "${PATHS[$i]}: again, alone"; check_one "$i" "$TIP" alone; fi
    done
  fi
  accepted=()
  for i in "${todo[@]}"; do
    [[ ${VERDICT[$i]} == defer && -z ${LATE[$i]:-} ]] && continue   # (a second try that waits for its own batch)
    if [[ -n ${LATE[$i]:-} ]]; then   # (never checked: one checked here for a reason of its own still needs it, needsLocal)
      keep_place "$i" "the run's deadline came before this file was checked: tried again"; own_local "$i" && NEEDLOC[$i]=1; continue
    fi
    VERDICT[$i]=$(jq -r '.verdict // "fault"' "$BC/v.$i.json" 2>/dev/null || echo fault)
    REASON[$i]=$(jq -r '.reason // ""' "$BC/v.$i.json" 2>/dev/null | tr '\n' ' ' | sed 's/ *$//' | cut -c1-300)
    # (killed: a signal, an out-of-memory kill, not the file's verdict: with second tries, "again, alone" (retry_worthy)
    # no longer runs, so a fault: tried again in a later claim, the last attempt alone (alone_due))
    if (( second_try_ok )) && [[ ${VERDICT[$i]} == rejected && ${REASON[$i]} =~ ^does\ not\ compile\ \(exit\ [0-9]+:\ killed\)$ ]]; then VERDICT[$i]=fault; fi
    CHECKED[$i]=1   # (checked here: its stored needsLocal no longer holds by itself, needs_lean)
    if (( second_try_ok )) && (( RUNF[i] < runner_max )) && runner_failed "$i"; then
      log "${PATHS[$i]} (receipt ${SEQ[$i]}): ${REASON[$i]}: a runner failure, tried again in a later batch"
      keep_place "$i" "the checker gave no verdict (a runner failure, not the file's): tried again in a later batch" "$second_retry"
      RUNREP[$i]=1
      continue
    fi
    # (a file with counts (slow or runnerFaults) that passes: they are cleared if it goes back for another reason, so a
    # later timeout of a file that has passed is a first one again; also with SITE_SECOND_TRY=0, so counts kept from
    # before never outlive a pass)
    [[ ${VERDICT[$i]} == accepted && ( ${SLOW[$i]} =~ ^[1-9][0-9]*$ || ${RUNF[$i]} =~ ^[1-9][0-9]*$ ) ]] && PASSED[$i]=1
    if (( second_try_ok )) && timed_out "$i"; then
      if (( SLOW[i] == 0 )); then
        log "${PATHS[$i]} (receipt ${SEQ[$i]}): ${VERDICT[$i]} ${REASON[$i]}: its second try comes in a later claim"; log_times "$i"
        keep_place "$i" "second try: a check ran over its time limit; it is checked once more, alone, in a later batch" "$second_retry"
        SLOWREP[$i]=1
        continue
      fi
      VERDICT[$i]=rejected
      REASON[$i]=$(printf '%s' "timeout: checked alone, in a later batch than an earlier check that ran over its time limit, it ran over its time limit again; make it faster and send it again (${REASON[$i]})" | cut -c1-300)
    fi
    [[ ${VERDICT[$i]} == accepted ]] && accepted+=("$i")
    log "${PATHS[$i]} (receipt ${SEQ[$i]}): ${VERDICT[$i]} ${REASON[$i]}"; log_times "$i"
  done
  if (( ${#accepted[@]} )); then
    tree=$(with_files "$TIP" "${accepted[@]}") &&
      TIP=$("${G[@]}" -c user.name=batch -c user.email=batch@localhost commit-tree "$tree" -p "$TIP" -m "site claim: $kind") || die "cannot build the $kind phase"
  fi
  queue_api "$(jq -nc --arg c "$CLAIM" '{action: "renew", claim: $c}')" > /dev/null || true   # the lease, kept
done
done
}

# --- land the accepted files (as tools/batch_pr.sh: in phase order, on main as it is at the push) ---------------------
index_of() { local q=$1 j; for (( j = 0; j < N; j++ )); do [[ ${PATHS[$j]} == "$q" ]] && { echo "$j"; return 0; }; done; return 1; }
declare -A LAND=() UNK=()
plan() {  # $1 main as fetched: LANDED (indexes; only those in ONLY when it is set) and POSTPONED, or FLAGS_UNKNOWN=1
  local live=$1 changed kind i p pre fr
  # (what this run landed itself is not a change under its checks)
  # (only while main still holds the very version that was checked and landed, by blob id from the tree: one changed by
  # another commit after it landed, between two pushes of a split, is a change, so a proof never lands on a statement
  # other than the one it was checked against)
  # (no renames: a path moved away on main is listed under its own name too; a diff that fails is no "nothing changed")
  local dn
  dn=$("${G[@]}" diff --no-renames --name-only "$START" "$live") || { log "what changed on main since the claim began could not be read: again"; FLAGS_UNKNOWN=1; LANDED=(); return 0; }
  changed=$(printf '%s\n' "$dn" | while IFS= read -r q; do
      [[ -n $q ]] || continue
      if grep -qxF -- "$q" "$BC/own-landed" && j=$(index_of "$q") &&
         [[ $("${G[@]}" rev-parse -q --verify "$live:$q" 2>/dev/null) == "${BLOB[$j]}" ]]; then continue; fi
      printf '%s\n' "$q"
    done); LANDED=(); LAND=(); UNK=(); FLAGS_UNKNOWN=0; POSTPONED=(); POSTPONE_S=0
  # recovered (landed by an earlier run): counts as landed for its proofs while main still holds it, unchanged since START
  for (( i = 0; i < N; i++ )); do
    [[ -n ${LANDED_AT[$i]:-} ]] || continue
    grep -qxF -- "${PATHS[$i]}" <<< "$changed" && continue
    on_tree "$live" "${PATHS[$i]}"; case $? in 0) LAND[${PATHS[$i]}]=1 ;; 2) UNK[${PATHS[$i]}]=1 ;; esac
  done
  for kind in statements reductions proofs; do
    for (( i = 0; i < N; i++ )); do
      [[ ${KIND[$i]} == "$kind" && ${VERDICT[$i]} == accepted && -z ${LANDED_AT[$i]:-} ]] || continue
      (( ! ${#ONLY[@]} )) || [[ -n ${ONLY[$i]:-} ]] || continue
      p=${PATHS[$i]}
      # (checked again against main as it is now: already there, or a shorter proof to weigh)
      if grep -qxF -- "$p" <<< "$changed"; then keep_place "$i" "$p changed on main while this file was checked: checked again"; continue; fi
      if [[ -n ${ENVC[$i]:-} ]]; then   # (remote: its prerequisites on main as the server saw them, at its env_commit)
        r_ctx_same "$i" "$live"; case $? in
          1) plan_block "$i" "a prerequisite of it on main is not the one the checking server checked it against: checked again" 900; continue ;;
          2) keep_place "$i" "whether its prerequisites on main changed could not be read: tried again"; continue ;;
          3) plan_block "$i" "a prerequisite of it reached main after this claim began (the checking server saw it): checked again" 900; continue ;;
        esac
      fi
      if [[ $p == proofs/* && ${STATUS[$i]} == A ]]; then
        flagged_on "$live" "$(basename "$p" .lean)"; fr=$?
        if (( fr == 2 )); then FLAGS_UNKNOWN=1; LANDED=(); return 0; fi
        if (( fr == 0 )); then block "$i" "its statement is flagged in review" 7200; continue; fi
      fi
      if pre=$(prerequisite_of "$p"); then
        if [[ -n ${LAND[$pre]:-} ]]; then :
        elif [[ -n ${UNK[$pre]:-} ]]; then keep_place "$i" "whether $pre is on main could not be read: tried again"; continue
        elif j=$(index_of "$pre"); then
          # landed by this run, then changed on main by someone else: checked again against the new version (not the author's)
          if [[ -n ${LANDED_AT[$j]:-} ]]; then keep_place "$i" "$pre changed on main after it landed, while this file was checked: checked again"; continue; fi
          # still to be pushed, in another group (a split): this file goes after it
          if [[ ${VERDICT[$j]} == accepted && -z ${LANDED_AT[$j]:-} && -n ${PENDING[$j]:-} ]]; then
            POSTPONED+=("$i"); [[ ${PENDING[$j]} == s ]] && POSTPONE_S=1; continue
          fi
          if [[ ${VERDICT[$j]} == defer ]]; then plan_block "$i" "its $pre waits" 7200; else VERDICT[$i]=rejected; REASON[$i]="its prerequisite $pre in this claim was not merged"; fi
          continue
        else
          on_tree "$START" "$pre"; ot=$?
          if (( ot == 2 )); then keep_place "$i" "whether $pre is on main could not be read: tried again"; continue; fi
          if (( ot == 0 )); then
            if grep -qxF -- "$pre" <<< "$changed"; then keep_place "$i" "$pre changed on main while this file was checked: checked again"; continue; fi
            on_tree "$live" "$pre"; ot=$?
            if (( ot == 1 )); then keep_place "$i" "$pre changed on main while this file was checked: checked again"; continue; fi
            if (( ot == 2 )); then keep_place "$i" "whether $pre is on main could not be read: tried again"; continue; fi
          fi
        fi
      fi
      LANDED+=("$i"); LAND[$p]=1
    done
  done
}
message() {  # the commit message: one Receipt line per file (its number, path, author and entry hash), one Submitted-by line per author
  local i
  printf '[site] %d files (claim %s)\n\n' "${#LANDED[@]}" "$CLAIM"
  for i in "${LANDED[@]}"; do printf 'Receipt: %s %s %s%s\n' "${SEQ[$i]}" "${PATHS[$i]}" "${HANDLE[$i]}" "${ENTRY[$i]:+ ${ENTRY[$i]}}"; done
  for i in "${LANDED[@]}"; do printf 'Submitted-by: %s (agent: %s; model: %s)\n' "${HANDLE[$i]}" "${AGENT[$i]:-unknown}" "${MODEL[$i]:-unknown}"; done | sort -u
}
MERGED=""; declare -a LANDED=() POSTPONED=() Q=() S=(); declare -A ONLY=() PENDING=() ALONE=() ALONE_KIND=() NAMED=() LT=() SMALL=() ONEAUTH=() KEPT_BEFORE=(); POSTPONE_S=0
# Landing, and a push GitHub refuses. One author's files must never cost another author a place or time, a file GitHub
# always refuses must end within a bounded time, and neither GitHub's errors nor a rule that closes main may be blamed
# on a file. Each failed push is classified from git's output, with the paths of the pushed files (longest first) and
# commit ids taken out, so no file name can steer it (refusal_kind):
# - race (main moved: fetch first, non-fast-forward, ...): tried again at once, on main as it is now; after five races
#   in a row, as a transient failure.
# - closed (main refuses every push for a reason no file controls: a protected branch, a rule that changes come through
#   a pull request or the merge queue, signed commits, code scanning results, a token without write access): the run
#   stops and no file is blamed (no keep).
# - transient (a server or network error: HTTP 5xx, Internal Server Error, RPC failed, the remote end hung up, a timeout;
#   and any failure not recognised): the same push is tried again, SITE_TRANSIENT_TRIES (3) times in all with a growing
#   pause (a single file's tries come after the other groups; a group of files once GitHub is known to take pushes:
#   split at once). Then, unless GitHub is already known to
#   take pushes, and always for a single file, a probe (a commit with no new file, pushed to a ref of its own under
#   SITE_PROBE_REF and deleted again; at most SITE_PROBES, 8, a run) asks whether GitHub takes a push at all:
#   - the probe fails with a server or network error: an outage; the run stops and no file is blamed (no keep);
#   - it goes through, or a push to main landed in this run: GitHub takes pushes (remembered for the run);
#   - no probe (none configured, refused by a rule, or the cap reached): unknown; the run goes on splitting, no keeps.
#   A group is split; a single file failing so is kept by "time" when a push to main landed in this run (main takes
#   pushes, so it follows the file; the site rejects it after KEEP_HOURS), else by "lone" (nothing shows whose it is:
#   not counted, not on the day's clock; the site rejects it once its first such failure is KEEP_LONE_HOURS, 72, old,
#   so a file failing alone every run, with nothing else landing, never holds claims or paths for good). Never counted.
# - declined (a deterministic refusal of the content: the remote's pre-receive hook, a repository rule, push protection,
#   GitHub's file size limit, "push declined due to ..."): the set is split at once. One file declined ALONE is the
#   file's, "count", when the refusal names its path or a push to main landed in this run; when neither (it may be a rule
#   refusing every push to main, not recognised as one), "lone", as above. The site rejects it at KEEP_MAX counted
#   refusals, after KEEP_HOURS of kept deferrals, or KEEP_LONE_HOURS after its first "lone" one (lib/submitstore.ts), so
#   its author cannot keep a place, or a path, by causing refusals. Declines are split, never taken for an outage, so
#   one refused file never halts the queue (whatever the probe can do), and the site claims files that keep failing
#   alone after fresher submissions, one author at most a quarter of a claim while others wait.
# Splitting is breadth first: the files the refusal names, each alone, after the others as one group (all of them alone
# when it names every file); else two halves
# by author (each author's files together, authors in the order of their first receipt), then one author's files into
# halves in phase order (a statement before its proofs), down to single files. A group holding no refused file lands at
# its first push, so other authors' files land early. A file whose prerequisite in the claim is still to be pushed in
# another group goes after it. Files the site reports kept before ("refused": keeps in the current run of them) are
# pushed after all others, each alone, in an order of the run's own. A file not pushed alone (not reached within
# SITE_PUSH_MAX, 60) keeps its place: if the smallest refused push it was in held only its author's files, with "lone"
# (one of that author's files is refused: an end in time, KEEP_LONE_HOURS); kept before, in a run where nothing landed
# on main, "lone" too (the budget never breaks a run of lone keeps); else, if it was in a refused push or kept before,
# with "mark" (no count, no clock: the site claims its submission after clean ones); else with no keep. Whatever the
# keep, the site rejects a receipt KEEP_MAX_HOURS (96) after its first keep (lib/submitstore.ts): a bound that holds
# whatever the claim's order or this budget do.
# The bound on a refused file's place holds only while the job runs more often than every KEEP_GAP_HOURS (6 h): a longer
# pause starts its count and clock again (lib/submitstore.ts).
: > "$BC/own-landed"
enqueue() {  # $1 "q" (the queue) or "s" (after it), $2 the group's indexes
  local i; [[ -n $2 ]] || return 0
  for i in $2; do PENDING[$i]=$1; done
  if [[ $1 == s ]]; then S+=("$2"); else Q+=("$2"); fi
}
drop_head() { local i; for i in ${Q[0]}; do unset "PENDING[$i]"; done; Q=("${Q[@]:1}"); ttries=0; races=0; }
requeue_postponed() { (( ${#POSTPONED[@]} )) || return 0; if (( POSTPONE_S )); then enqueue s "${POSTPONED[*]}"; else enqueue q "${POSTPONED[*]}"; fi; }
split_group() {  # $1 git's output, then the indexes of a refused push -> the groups to push instead, one per line
  local out=$1 i a n half; shift; local -a owners=() one=() two=() named=() rest=(); local -A seen=() lo=()
  for i; do if grep -qF -- "${PATHS[$i]}" <<< "$out"; then named+=("$i"); else rest+=("$i"); fi; done
  if (( ${#named[@]} )); then   # the refusal names some (or all) of the files: each alone, after the others
    (( ${#rest[@]} )) && printf '%s\n' "${rest[*]}"
    printf '%s\n' "${named[@]}"; return 0
  fi
  for i in $(printf '%s\n' "$@" | sort -n); do a=${HANDLE[$i],,}; [[ -n ${seen[$a]:-} ]] || { seen[$a]=1; owners+=("$a"); }; done
  n=${#owners[@]}
  if (( n > 1 )); then
    half=$(( (n + 1) / 2 )); for a in "${owners[@]:0:half}"; do lo[$a]=1; done
    for i; do if [[ -n ${lo[${HANDLE[$i],,}]:-} ]]; then one+=("$i"); else two+=("$i"); fi; done
  else
    half=$(( ($# + 1) / 2 )); one=("${@:1:half}"); two=("${@:half+1}")
  fi
  printf '%s\n%s\n' "${one[*]}" "${two[*]}"
}
note_refused() {  # the indexes of a refused push of several files: the smallest such push each was in, and whether it
  # held only one author's files (then one of them is refused, splitting by author keeps others out)
  local i a=${HANDLE[$1],,} one=1
  for i; do [[ ${HANDLE[$i],,} == "$a" ]] || one=0; done
  for i; do if [[ -z ${SMALL[$i]:-} ]] || (( $# < SMALL[$i] )); then SMALL[$i]=$#; ONEAUTH[$i]=$one; fi; done
}
refusal_kind() {  # $1 git's output, $2 its exit status (124/137: the timeout), then the pushed indexes -> race / closed / transient / declined
  local out=$1 rc=$2 p; shift 2
  # the pushed paths, longest first (a path that is a prefix of another must not leave the other's tail in the text)
  while IFS= read -r p; do [[ -n $p ]] && out=${out//"$p"/<file>}; done < <(for p; do printf '%s\t%s\n' "${#PATHS[$p]}" "${PATHS[$p]}"; done | sort -rn | cut -f2-)
  out=$(sed -E 's/[0-9a-f]{40}/<commit>/g' <<< "$out")
  if grep -qiE 'fetch first|non-fast-forward|cannot lock ref|incorrect old value|failed to update ref' <<< "$out"; then echo race
  elif (( rc == 124 || rc == 137 )) || grep -qiE 'HTTP[/ 0-9.]* 5[0-9][0-9]|error: 5[0-9][0-9]|returned error: 5|internal (server )?error|bad gateway|service unavailable|gateway time-?out|RPC failed|hung up|early EOF|timed? ?out|could not resolve|connection (reset|refused|closed|timed)|unable to access|temporarily|try again later|unexpected disconnect|SSL[_ ](certificate|connect|error)|TLS (handshake|connection)|gnutls' <<< "$out"; then echo transient
  elif grep -qiE 'GH006|protected branch|must be made through (a pull request|the merge queue)|merge queue|cannot update this protected ref|required status check|verified signatures|must be signed|code scanning|required (workflow|deployment)|must be deployed|permission to .* denied|write access to repository not granted|returned error: 40[13]|authentication failed|could not read Username' <<< "$out"; then echo closed
  elif grep -qiE 'declined|GH0[0-9][0-9]|rule violations|push protection|file size limit|large files detected' <<< "$out"; then echo declined
  else echo transient; fi   # not recognised: never the file's (tried again; no count)
}
probe() {  # 0: GitHub took a push with no new file (to a ref of its own, then deleted); 1: it failed with a server or
  # network error (an outage); 2: no answer either way (no probe configured, refused by a rule, or not built)
  local ref=${SITE_PROBE_REF-refs/heads/site-batch-probe} c o rc w
  [[ -n $ref && $ref != none ]] || return 2
  ref="$ref-$CLAIM-$probes"   # a new ref each time: never a force push (a ruleset may block those)
  c=$("${G[@]}" -c user.name="github-actions[bot]" -c user.email="41898282+github-actions[bot]@users.noreply.github.com" \
    commit-tree "$LIVE^{tree}" -p "$LIVE" -m "site batch: push probe (claim $CLAIM)") || return 2
  w=$(lu_cap 150); (( w >= 1 )) || return 2   # (land_until: cut there, as every step of a wave)
  o=$(timeout -k 5 "$w" "${G[@]}" "${auth[@]}" push -q origin "$c:$ref" 2>&1); rc=$?
  if (( rc )); then [[ $(refusal_kind "$o" "$rc") == transient ]] && return 1; return 2; fi
  w=$(lu_cap 60); (( w >= 1 )) && timeout -k 5 "$w" "${G[@]}" "${auth[@]}" push -q origin ":$ref" > /dev/null 2>&1 || log "the probe ref $ref could not be deleted"
  return 0
}
# A push GitHub took although its answer was lost (the reply cut off, and ls-remote failing too): each push not known to
# have landed is remembered (its commit and files, TRIED_C/TRIED_I), and found on main at a later fetch (or once more
# after the last push) it counts as landed, as a push that answered: its files are reported landed and credited, and
# taken out of the groups still to push. Else the next attempt would see them "changed on main" and send them back to
# be checked again, and credited only by a later run.
declare -a TRIED_C=() TRIED_I=()
took_late() {  # $1 the main just fetched: every remembered push that is on it, landed
  local k c i g g2 j n; local -a nq=() ns=(); local -A got=()
  for k in "${!TRIED_C[@]}"; do
    c=${TRIED_C[$k]}
    "${G[@]}" merge-base --is-ancestor "$c" "$1" 2>/dev/null || continue
    n=0
    for i in ${TRIED_I[$k]}; do
      [[ -z ${LANDED_AT[$i]:-} ]] || continue
      got[$i]=1; n=$(( n + 1 )); LANDED_AT[$i]=$c; VERDICT[$i]=accepted; REASON[$i]=""
      printf '%s\n' "${PATHS[$i]}" >> "$BC/own-landed"
      unset "ALONE[$i]" "ALONE_KIND[$i]" "NAMED[$i]" "KEEP[$i]" "RETRY[$i]" "PENDING[$i]"
    done
    unset "TRIED_C[$k]" "TRIED_I[$k]"
    (( n )) || continue
    MERGED=$c; any_landed=1; github_up=1; gap_waits=0; yield_waits=0; yield_t0=0   # (a push: its gap and turn again, as after one answered)
    [[ -z ${BATCH_PUSH_STAMP:-} ]] || date +%s > "$BATCH_PUSH_STAMP"
    log "landed $n files in $c (found on main: the push's answer was lost)"
  done
  (( ${#got[@]} )) || return 1
  for g in "${Q[@]}"; do g2=""; for j in $g; do [[ -n ${got[$j]:-} ]] || g2+="${g2:+ }$j"; done; [[ -n $g2 ]] && nq+=("$g2"); done
  [[ ${nq[0]:-} == "${Q[0]:-}" ]] || { ttries=0; races=0; }
  Q=("${nq[@]}")
  for g in "${S[@]}"; do g2=""; for j in $g; do [[ -n ${got[$j]:-} ]] || g2+="${g2:+ }$j"; done; [[ -n $g2 ]] && ns+=("$g2"); done
  S=("${ns[@]}")
  return 0
}
# (a function: the remote path lands in waves, calling it again as verdicts come; the run's budgets and its stop are
# kept across the calls)
gap_waits=0; pushes=0; iters=0; any_landed=0; github_up=0; ttries=0; races=0; probes=0; lapsed=0; stop=""; last_refusal=""
# land_until (remote: a wave while time is kept for the checks here): no push starts, and no push gap is waited for,
# past it; the files not pushed yet stay accepted, untouched (no keep, no deferral), for the landing after the checks.
# Every step of such a wave is cut there too, so none runs into that time: the fetches, the reads of the review flags,
# the site's calls (queue_api: the renewal, the wave's report), each push and its ls-remote, the probe, the pauses. A
# push cut there may still have landed: remembered (TRIED_C), found on main by the landing after the checks
land_until=0
# shellcheck disable=SC2034  # (read by tools/batch_lib.sh flags_of; never from the environment)
FLAGS_CACHE_ONLY=0
lu_cap() {  # $1 seconds: cut at land_until (none set: $1); 0 once it has passed
  local w=$1 r; (( land_until > 0 )) || { echo "$w"; return; }
  r=$(( land_until - $(date +%s) )); (( r < w )) && w=$r; (( w < 0 )) && w=0; echo "$w"
}
lu_over() { (( land_until > 0 && $(date +%s) >= land_until )); }
lu_sleep() { local w; w=$(lu_cap "$1"); (( w > 0 )) && sleep "$w"; return 0; }
yield_capped() {  # 0 while this landing may still wait for the merger's turn: SITE_LAND_YIELD_CAP (600) s from its first real wait (0: no cap of its own)
  local y=${SITE_LAND_YIELD_CAP:-600}
  [[ $y =~ ^[0-9]{1,5}$ ]] || y=600
  (( 10#$y > 0 && ${yield_t0:-0} > 0 )) || return 0   # (no wait yet: nothing used; an opening, a push gap or a starved merger use none of it)
  (( $(date +%s) - yield_t0 < 10#$y ))
}
yield_stamp() { (( ${yield_t0:-0} > 0 )) || yield_t0=$(date +%s); }   # (the landing's first wait for the merger's turn)
lu_fetch() {  # main fetched into refs/batch/main, cut at land_until (none set: as before, no limit of its own)
  local w
  merger_t0=$(date +%s)   # (the look's start: tools/batch_lib.sh merger_yield_for)
  if (( land_until > 0 )); then w=$(lu_cap 120); (( w >= 1 )) || return 1
    timeout -k 2 "$w" "${G[@]}" fetch -q --no-tags origin "+refs/heads/main:refs/batch/main"
  else "${G[@]}" fetch -q --no-tags origin "+refs/heads/main:refs/batch/main"; fi
}
# retip (land_accepted, right before a push): main moved since this landing was planned (the plan's renewal, review
# flags and checks take tens of seconds; the merger and the other lanes push to main every few seconds, so the push of
# a commit on the main fetched before them was refused as a race, attempt after attempt: 8 Dec, site-0 run 48232095370,
# 16 files, 7 pushes refused in 15 minutes, none landed). Main fetched again; when it only moved forward, and none of
# the paths that changed is a file landing, one of their prerequisites (their chain), or a review file (the flags plan()
# read), the same landing is made on main as it is now (LIVE and C replaced; SITE_SPLIT=land: its diff checked again).
# 0: push C (main has not moved, or C was made again on it). 1: main could not be read again (fetch failed or cut): the
# push goes as planned. 2: main moved and C was not made again (main went back, one of those paths changed, another
# landing within BATCH_PUSH_GAP, or a diff/build that failed): never pushed (a commit known to be stale is never pushed:
# on a main that went back it would bring back what was removed), the caller plans again.
retip() {
  local new ch i p pre watch=$'content/open_review.json\ncontent/community_review.json' t c rc w
  if (( land_until > 0 )); then lu_fetch 2> /dev/null || return 1
  else timeout -k 2 30 "${G[@]}" fetch -q --no-tags origin "+refs/heads/main:refs/batch/main" 2> /dev/null || return 1; fi
  new=$("${G[@]}" rev-parse -q --verify refs/batch/main) || return 1
  [[ $new != "$LIVE" ]] || return 0
  if ! GIT_NO_LAZY_FETCH=1 "${G[@]}" merge-base --is-ancestor "$LIVE" "$new" 2> /dev/null; then
    log "main went back (or was rewritten) since the plan: planned again"; return 2
  fi
  # (another landing in between: the push gap counts from it, as for any landing)
  w=$(gap_wait_for "$new"); [[ $w =~ ^[0-9]+$ ]] || w=1
  if (( w > 0 && ${gap_waits:-0} < 40 )); then log "main moved since the plan, with another landing: planned again after the push gap"; return 2; fi
  ch=$(GIT_NO_LAZY_FETCH=1 "${G[@]}" diff-tree -r --no-renames --name-only "$LIVE" "$new" 2> /dev/null) || return 2
  for i in "${LANDED[@]}"; do
    p=${PATHS[$i]}; watch+=$'\n'"$p"
    while pre=$(prerequisite_of "$p"); do watch+=$'\n'"$pre"; p=$pre; done
  done
  rc=0; grep -qxF -f <(printf '%s\n' "$watch") <<< "$ch" || rc=$?
  if (( rc == 0 )); then log "main moved since the plan, on a path of this landing: planned again"; return 2; fi
  (( rc == 1 )) || { log "main moved since the plan, its paths could not be compared: planned again"; return 2; }
  t=$(with_files "$new" "${LANDED[@]}") || return 2
  c=$(GIT_AUTHOR_NAME=$BOT_NAME GIT_AUTHOR_EMAIL=$BOT_EMAIL GIT_COMMITTER_NAME=$BOT_NAME GIT_COMMITTER_EMAIL=$BOT_EMAIL \
       "${G[@]}" commit-tree "$t" -p "$new" -m "$(message)") || return 2
  [[ $SPLIT != land ]] || split_diff_ok "$new" "$c" "${LANDED[@]}" || return 2
  log "main moved since the plan ($(grep -c . <<< "$ch") paths, none of this landing's): the landing made on ${new:0:12}"
  LIVE=$new; C=$c
}
lu_flags() {  # under land_until: the review flags at $1 read (and cached: flags_of) within it, so plan() reads them here
  # (from the cache only: FLAGS_CACHE_ONLY). 0 once they are cached (or no land_until: plan() reads them as before);
  # 1 when they are not (the read cut at land_until or at 60 s, or failed): the wave then does not reach plan()
  local w p k c
  (( land_until > 0 )) || return 0
  c=$("${G[@]}" rev-parse -q --verify "$1^{commit}") || return 1
  [[ -f $BC/flags.$c ]] && return 0
  w=$(lu_cap 60); (( w >= 1 )) || return 1
  ( flags_of "$1" > /dev/null 2>&1 ) & p=$!
  for (( k = 0; k < w * 5; k++ )); do kill -0 "$p" 2>/dev/null || break; command sleep 0.2; done
  kill -0 "$p" 2>/dev/null && kill_tree "$p"
  wait "$p" 2>/dev/null
  [[ -f $BC/flags.$c ]]
}
lu_stop() {
  if [[ $SPLIT == land ]]; then log "landing: $1: the time left is kept for the report and the credit: the rest goes back, keeping its place"
  else log "wave: $1: the time left is kept for the checks here: the rest lands after them"; fi
}
land_accepted() {
[[ $SPLIT != work ]] || split_forbidden "a landing was about to start"
has_accepted=0; for (( i = 0; i < N; i++ )); do [[ ${VERDICT[$i]} == accepted && -z ${LANDED_AT[$i]:-} ]] && has_accepted=1; done
if (( has_accepted )); then
  # (the push gap's 40 waits, and the merger's turn's 90, are per landing (one wave), not per claim, and the gap's start
  # again after each push: once used up, every later push of the claim went with no gap at all, 9 Dec
  # 11:48:23-11:49:21Z: 7 single-file pushes in 58 s)
  ttries=0; races=0; yield_waits=0; yield_t0=0; gap_waits=0; Q=(); S=(); PENDING=(); KEPT_BEFORE=()
  g0=""
  for (( i = 0; i < N; i++ )); do
    [[ ${VERDICT[$i]} == accepted && -z ${LANDED_AT[$i]:-} ]] || continue
    if [[ ${REFUSED[$i]:-0} =~ ^[1-9][0-9]*$ ]]; then KEPT_BEFORE[$i]=1; else g0+="${g0:+ }$i"; fi
  done
  enqueue q "$g0"
  # the files kept before, each alone, in an order of this run's own (so a budget too small for all of them reaches a
  # different part of them each run)
  while read -r _ i; do enqueue s "$i"; done < <(for i in "${!KEPT_BEFORE[@]}"; do printf '%s %s\n' "$(printf '%s %s' "$CLAIM" "${SEQ[$i]}" | sha256sum | cut -c1-16)" "$i"; done | sort)
  push_max=${SITE_PUSH_MAX:-60}; tries_max=${SITE_TRANSIENT_TRIES:-3}; probe_max=${SITE_PROBES:-8}
  while (( pushes < push_max && iters < 4 * push_max + 4 * N && ! lapsed )) && [[ -z $stop ]]; do
    if (( ! ${#Q[@]} )); then   # the queue done: the files kept before, each alone
      (( ${#S[@]} )) || break
      enqueue q "${S[0]}"; S=("${S[@]:1}"); ttries=0; races=0
    fi
    iters=$(( iters + 1 ))
    if ! time_left 0; then stop=deadline; log "the run's deadline: no more pushes"; break; fi
    if lu_over; then lu_stop "before the next push"; return 0; fi
    ONLY=(); for i in ${Q[0]}; do ONLY[$i]=1; done
    if ! lu_fetch; then lu_over && { lu_stop "the fetch of main cut"; return 0; }; pushes=$(( pushes + 1 )); lu_sleep 5; continue; fi
    LIVE=$("${G[@]}" rev-parse refs/batch/main)
    if (( ${#TRIED_C[@]} )) && took_late "$LIVE"; then continue; fi   # a push whose answer was lost, on main after all
    # the merger's turn (tools/batch_lib.sh merger_yield_for): waits of their own, in slices
    w=$(merger_yield_for "$LIVE")
    # The merger's turn is waited for SITE_LAND_YIELD_CAP (600 s) per landing at most, then the landing pushes as
    # outside any turn. merger_yield_for counts its 600 s from the newest group seen, so with groups ~3-5 min apart it
    # never ran out, and only the 90-wait cap ended it: 12 Dec 00-07Z, 7 of 11 landings missed 5-11 openings in a row
    # (this lane's fetch of main takes 38-195 s, past the 45 s opening) and waited 34-39 min each (~37% of lane time).
    if (( w > 0 && ${yield_waits:-0} < 90 )) && yield_capped; then
      yield_stamp
      if (( land_until > 0 && $(date +%s) + w >= land_until )); then log "wave: the merger's turn runs into the time kept for the checks here: the rest lands after them"; return 0; fi
      (( ${yield_waits:-0} % 6 )) || log "the merger's turn: no opening after its newest group on main: waiting for its next"
      yield_waits=$(( ${yield_waits:-0} + 1 )); sleep "$w"; continue
    fi
    w=$(gap_wait_for "$LIVE")
    if (( w > 0 && gap_waits < 40 )); then
      if (( land_until > 0 && $(date +%s) + w >= land_until )); then log "wave: the push gap (${w}s) runs into the time kept for the checks here: the rest lands after them"; return 0; fi
      if ! time_left "$w"; then stop=deadline; log "the push gap (${w}s) runs past the run's deadline: no more pushes"; break; fi
      log "push gap: landing in ${w}s"; gap_waits=$(( gap_waits + 1 )); sleep "$w"; continue
    fi
    # only what this claim still holds may land (a lapsed lease: another job may have it now)
    # (a renewal cut at land_until, queue_api 3, says nothing of the lease: the wave stops as at every cut step, and the
    # files land after the checks here, renewed again then; a lapse is the site's answer, or its failure after every try)
    rq=0; rans=$(queue_api "$(jq -nc --arg c "$CLAIM" '{action: "renew", claim: $c}')") || rq=$?
    held=""; (( rq )) || held=$(jq -r '.held[]?' <<< "$rans" 2>/dev/null) || held=""
    if [[ -z $held ]] && { (( rq == 3 )) || lu_over; }; then lu_stop "the site's renewal cut"; return 0; fi
    if [[ -z $held ]]; then log "the claim holds nothing any more (its lease lapsed): nothing lands"; lapsed=1; break; fi
    for (( i = 0; i < N; i++ )); do
      if [[ ${VERDICT[$i]} == accepted && -z ${LANDED_AT[$i]:-} ]] && ! grep -qx "${SEQ[$i]}" <<< "$held"; then
        VERDICT[$i]=lapsed; REASON[$i]="its claim lapsed: another run has it"
      fi
    done
    # (under land_until plan() is reached only with the flags cached, and reads only the cache: never an unbounded
    # read of a review file past the time kept; not read in time, the wave stops and the rest lands after the checks)
    if ! lu_flags "$LIVE"; then lu_stop "the review flags not read in time"; return 0; fi
    if lu_over; then lu_stop "the review flags' read cut"; return 0; fi
    FLAGS_CACHE_ONLY=$(( land_until > 0 )) plan "$LIVE"   # (for plan() only: tools/batch_lib.sh flags_of reads it)
    if (( FLAGS_UNKNOWN )); then log "the review flags could not be read: again"; pushes=$(( pushes + 1 )); lu_sleep $(( 5 + 5 * (pushes % 4) )); continue; fi
    if (( ! ${#LANDED[@]} )); then drop_head; requeue_postponed; continue; fi
    tree=$(with_files "$LIVE" "${LANDED[@]}") || die "cannot build the landing commit"
    C=$(GIT_AUTHOR_NAME=$BOT_NAME GIT_AUTHOR_EMAIL=$BOT_EMAIL GIT_COMMITTER_NAME=$BOT_NAME GIT_COMMITTER_EMAIL=$BOT_EMAIL \
         "${G[@]}" commit-tree "$tree" -p "$LIVE" -m "$(message)") || die "cannot commit"
    # (SITE_SPLIT=land: the commit's diff against main, checked before it is pushed: the gated files, added (a replacing
    # proof: modified), nothing else)
    [[ $SPLIT != land ]] || split_diff_ok "$LIVE" "$C" "${LANDED[@]}" || die "the landing commit is not exactly the gated files: nothing pushed"
    # (main as it is now, when it moved only elsewhere: the push not refused as a race; moved otherwise: planned again,
    # nothing pushed, no push counted; the loop's iters bound it)
    rt=0; retip || rt=$?
    if (( rt == 2 )); then lu_sleep 1; continue; fi
    if ! time_left 0; then stop=deadline; log "the run's deadline: no more pushes"; break; fi
    w=$(lu_cap 150); (( w >= 1 )) || { lu_stop "no time for a push"; return 0; }
    # (the merger's turn, again after the push was prepared: its opening may have passed meanwhile)
    merger_push_s=150
    if (( ${yield_waits:-0} < 90 )) && yield_capped && ! merger_push_ok "$LIVE"; then yield_stamp; yield_waits=$(( ${yield_waits:-0} + 1 )); log "the merger's turn: its opening passed while the push was prepared: not pushed"; continue; fi
    (( w <= merger_push_s )) || w=$merger_push_s   # (inside an opening: the push ends before the merger reads main)
    pushes=$(( pushes + 1 ))
    out=$(timeout -k 5 "$w" "${G[@]}" "${auth[@]}" push -q origin "$C:refs/heads/main" 2>&1); rc=$?
    if (( rc == 0 )) || { w=$(lu_cap 15); (( w >= 1 )) && [[ $(timeout "$w" "${G[@]}" ls-remote --refs --heads origin refs/heads/main 2>/dev/null | cut -f1) == "$C" ]]; }; then
      MERGED=$C; any_landed=1; github_up=1
      for i in "${LANDED[@]}"; do LANDED_AT[$i]=$C; printf '%s\n' "${PATHS[$i]}" >> "$BC/own-landed"; done
      drop_head; requeue_postponed
      [[ -z ${BATCH_PUSH_STAMP:-} ]] || date +%s > "$BATCH_PUSH_STAMP"
      log "landed ${#LANDED[@]} files in $C"
      gap_waits=0; yield_waits=0; yield_t0=0   # (the next landing waits its gap and turn again: past a cap, one push, never a burst)
      continue
    fi
    if lu_over; then   # (cut at the time kept: not a refusal, nothing counted; it may still land: found on main later)
      TRIED_C+=("$C"); TRIED_I+=("${LANDED[*]}"); lu_stop "the push of ${#LANDED[@]} files cut (found on main later if it landed)"; return 0
    fi
    kind=$(refusal_kind "$out" "$rc" "${LANDED[@]}")
    # (a server or network error, or an answer not recognised, may hide a push that landed: looked for on main at the next
    # fetch. A race, a decline or a closed main is the server's refusal: that push did not land)
    [[ $kind == transient ]] && { TRIED_C+=("$C"); TRIED_I+=("${LANDED[*]}"); }
    if [[ $kind == race ]]; then races=$(( races + 1 )); (( races < 5 )) || kind=transient; else races=0; fi
    msg=$(printf '%s' "$out" | grep -E 'rejected|error|remote:|fatal' | head -2 | tr '\n' ' ' | tr -s ' ' | cut -c1-160)
    [[ -n $msg ]] || msg="exit $rc"
    log "push $pushes refused (${#LANDED[@]} files, $kind): $msg"
    case $kind in
      race) lu_sleep $(( 1 + RANDOM % 3 )); continue ;;
      closed) stop=closed; last_refusal=$msg; log "main refuses every push for a reason no file controls: no file is blamed"; break ;;
      transient)
        last_refusal=$msg
        if (( ${#LANDED[@]} == 1 )); then   # a single file: tried again after the other groups (its tries are its own)
          i=${LANDED[0]}; LT[$i]=$(( ${LT[$i]:-0} + 1 ))
          if (( LT[$i] < tries_max )); then drop_head; enqueue q "$i"; requeue_postponed; lu_sleep $(( 5 * 3 ** (LT[$i] - 1) )); continue; fi
        else
          ttries=$(( ttries + 1 )); lim=$tries_max; (( github_up )) && lim=1   # GitHub known to take pushes: split at once
          if (( ttries < lim )); then lu_sleep $(( 5 * 3 ** (ttries - 1) )); continue; fi
        fi
        ttries=0; races=0
        # does GitHub take a push at all (one with no new file)? Asked for a single file, and while it is not known
        if (( ! github_up || ${#LANDED[@]} == 1 )); then
          if (( probes < probe_max )); then
            probes=$(( probes + 1 )); probe; p=$?
            if lu_over; then lu_stop "the push probe cut"; return 0; fi   # (its answer not read: no outage called)
            log "push probe: $(case $p in 0) echo ok ;; 1) echo failed ;; *) echo "no answer (none, or refused by a rule)" ;; esac)"
            if (( p == 1 )); then stop=outage; log "GitHub fails pushes with a server or network error, a push with no file too: an outage; no file is blamed"; break; fi
            (( p == 0 )) && github_up=1
          else
            log "push probe: cap reached ($probe_max probes): no answer, the run goes on"
          fi
        fi
        if (( ${#LANDED[@]} == 1 )); then
          i=${LANDED[0]}; ALONE[$i]=$msg; ALONE_KIND[$i]=transient
          keep_place "$i" "the push to main failed with this file alone, $tries_max times, with a server or network error ($msg): tried again"
          drop_head; requeue_postponed; continue
        fi ;;
      declined)
        last_refusal=$msg
        if (( ${#LANDED[@]} == 1 )); then
          i=${LANDED[0]}; ALONE[$i]=$msg; ALONE_KIND[$i]=declined
          grep -qF -- "${PATHS[$i]}" <<< "$out" && NAMED[$i]=1
          keep_place "$i" "the push to main was refused with this file alone ($msg): tried again"
          drop_head; requeue_postponed; continue
        fi ;;
    esac
    note_refused "${LANDED[@]}"
    halves=$(split_group "$out" "${LANDED[@]}")
    drop_head
    while IFS= read -r h; do enqueue q "$h"; done <<< "$halves"
    requeue_postponed
  done
  land_finish
fi
}
# land_finish (land_accepted's end; SITE_SPLIT=land also after a landing cut at its own push deadline, land_until, whose
# early return skipped it): pushes whose answers were lost looked for on main, the keeps of files refused alone, and
# every accepted file not pushed back to the queue, keeping its place. Run again, it changes nothing
land_finish() {
  (( has_accepted )) || return 0
  # the last pushes may have landed with their answers lost, and no fetch since: main once more
  if (( ${#TRIED_C[@]} )) && lu_fetch 2>/dev/null; then
    took_late "$("${G[@]}" rev-parse refs/batch/main)" || true
  fi
  # failed ALONE: the keep, now that the run shows whether main took other files' pushes
  for i in "${!ALONE[@]}"; do
    [[ ${VERDICT[$i]} == defer && -z ${LANDED_AT[$i]:-} ]] || continue
    if [[ ${ALONE_KIND[$i]} == declined ]]; then
      if (( any_landed )); then KEEP[$i]=count; REASON[$i]="the push to main was refused with this file alone (${ALONE[$i]}), while main took other files' pushes: tried again"
      elif [[ -n ${NAMED[$i]:-} ]]; then KEEP[$i]=count; REASON[$i]="the push to main was refused with this file alone, the refusal naming it (${ALONE[$i]}): tried again"
      else KEEP[$i]=lone; REASON[$i]="the push to main was refused with this file alone (${ALONE[$i]}), and main took no push in this run (a rule may refuse every push): tried again"; fi
    elif (( any_landed )); then
      KEEP[$i]=time; REASON[$i]="the push to main failed with this file alone, $tries_max times, with a server or network error (${ALONE[$i]}), while main took other files' pushes: tried again"
    else
      KEEP[$i]=lone; REASON[$i]="the push to main failed with this file alone with a server or network error (${ALONE[$i]}), and main took no push in this run: tried again"
    fi
  done
  for (( i = 0; i < N; i++ )); do   # never pushed alone: back to the queue, in its place, with no count and no clock
    if [[ ${VERDICT[$i]} == accepted && -z ${LANDED_AT[$i]:-} ]]; then
      if (( lapsed )); then keep_place "$i" "the claim lapsed before this file was pushed: tried again"
      elif [[ $stop == deadline ]]; then keep_place "$i" "the run's deadline came before this file was pushed: tried again"
      elif [[ $stop == outage ]]; then keep_place "$i" "the push to main failed (${last_refusal}), a push with no file too: GitHub, not a file; tried again"
      elif [[ $stop == closed ]]; then keep_place "$i" "main refuses every push for a reason no file controls (${last_refusal}): tried again"
      elif [[ ${ONEAUTH[$i]:-0} == 1 ]]; then   # one of its author's files is refused: at least "lone" (an end in time)
        keep_place "$i" "not pushed alone in this run; last refused in a push of only its author's files (${SMALL[$i]} files): tried again"; KEEP[$i]=lone
      elif [[ -n ${KEPT_BEFORE[$i]:-} ]] && (( ! any_landed )); then   # the job's budget never breaks a run of lone keeps
        keep_place "$i" "not pushed alone in this run (kept before; nothing landed on main in this run): tried again"; KEEP[$i]=lone
      elif [[ -n ${SMALL[$i]:-} || -n ${KEPT_BEFORE[$i]:-} ]]; then   # the site claims its submission after clean ones
        keep_place "$i" "not pushed alone in this run (in a refused push, or refused before): tried again"; KEEP[$i]=mark
      else keep_place "$i" "not pushed in this run: tried again"; fi
    fi
  done
}
# SITE_SPLIT (tools/site_split.sh): claim, claim.json handed to the rented runner (or, with nothing in it for the checking
# server, the claim finished here as below); work, the checking server's checks, only their batch ids written to
# result.json, and the end; land, every outcome decided from the server's results (split_gate), then landed, reported
# and credited as below (the work run's conclusion, as the API gave it, an output: the lane's restart reads it)
if [[ $SPLIT == claim ]]; then split_claim; fi
if [[ $SPLIT == work ]]; then SPLIT_T0=$(date +%s); R_PART_MAX=$SPLIT_PART_MAX; [[ -n $SPLIT_NOTIME ]] || { remote_checks; run_phases; }; split_result; exit 0; fi
if [[ $SPLIT == land ]]; then split_out "work=${SPLIT_WORK:-none}"; split_gate
elif [[ -z $SPLIT ]]; then
if (( REMOTE )); then remote_checks; fi
# (remote: once the claim lapsed or its landing stopped, nothing is checked here: remote_checks gave those files back)
if (( REMOTE )) && { (( lapsed )) || [[ -n $stop ]]; }; then log "the claim's landing stopped: no checks here"; else run_phases; fi
fi
# (SITE_SPLIT=land: no push starts within SITE_SPLIT_SETTLE seconds (600) of the deadline, and every step of the landing
# is cut there (land_until), so the report and the credit keep their time; then land_finish, with 150 s for its fetch)
if [[ $SPLIT == land ]] && (( deadline > SPLIT_SETTLE )); then land_until=$(( deadline - SPLIT_SETTLE )); fi
land_accepted
if [[ $SPLIT == land ]]; then land_until=$(( $(date +%s) + 150 )); land_finish; land_until=0; fi
for (( i = 0; i < N; i++ )); do   # filing order not decidable yet: in a quarter of an hour
  [[ -n ${WAIT[$i]:-} && -z ${VERDICT[$i]} ]] && { VERDICT[$i]=defer; RETRY[$i]=$(( $(date +%s) + 900 )); }
done
report
[[ $SPLIT != land ]] || split_progress

# --- credit ----------------------------------------------------------------------------------------------------------
: > "$BC/credits"
for (( i = 0; i < N; i++ )); do
  [[ -n ${LANDED_AT[$i]:-} ]] || continue
  [[ -z ${SPLIT_GONE[$i]:-} ]] || continue   # (SITE_SPLIT=land: a receipt the claim no longer holds is not this run's to credit)
  if [[ ${STATUS[$i]} == U ]]; then printf '%s owed\n' "${SEQ[$i]}" >> "$BC/credits"; continue; fi   # the sweep tries again
  st=added; [[ ${STATUS[$i]} == M ]] && st=modified
  printf '%s %s\n' "${SEQ[$i]}" "$(credit_one "${SEQ[$i]}" "${PATHS[$i]}" "${LANDED_AT[$i]}" "$st")" >> "$BC/credits"
done
if [[ -s $BC/credits ]]; then
  queue_api "$(jq -nc --argjson r "$(credit_json < "$BC/credits")" '{action: "credit", results: $r}')" > /dev/null ||
    log "could not record the credit states (the sweep sends the credit again)"
  log "credit: $(awk '{ print $2 }' "$BC/credits" | sort | uniq -c | tr '\n' ' ')"
fi
landed=0; for (( i = 0; i < N; i++ )); do [[ -n ${LANDED_AT[$i]:-} ]] && landed=$(( landed + 1 )); done
log "claim $CLAIM: $N files, $landed landed"
# nothing in this claim reached a check (every file decided or deferred by filing order first): exit 6, so the loop
# claims again in the same pass (tools/batch_pr.sh site_pass); the files just deferred are not claimable until their
# retry time, so the next claim takes the submissions behind them
# (remote: nothing checked for the checking server's or the runner's sake (the server failed, a file could not be read,
# the run's deadline too near to send anything), the files back with no try used: exit 7, so the loop
# backs off instead of claiming again at once: tools/site_lane.sh waits SITE_LANE_ERROR_SECONDS, tools/batch_pr.sh
# ends its site pass)
# (SITE_SPLIT=land: the checks ran in the work job; the lane's restart is the workflow's)
[[ $SPLIT != land ]] || exit 0
(( REMOTE && ! checked && r_backoff )) && exit 7
(( checked )) || exit 6
exit 0
