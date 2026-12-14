#!/usr/bin/env bash
# Merge an accepted pull request with git, when GitHub's merge API refuses this workflow's token ("Resource not
# accessible by integration": #7514, #7562, #7031, ... were accepted on 27 November and never merged).
# Called by tools/verdict_one.sh after every one of its checks passed (one-file rule from the head or merge ref, head pinned,
# trusted re-lint, shortest-proof rule); trusted: it never runs pull request code. Each merge is one commit on top of
# main whose tree is main's plus exactly the checked file (the blob at HEAD_SHA), with the pull request's head as second
# parent, so GitHub marks the pull request merged (its head becomes part of main); the commit is checked to change that
# one path and nothing else, and the duplicate and shortest-proof rules are applied again against main as it is at push
# time. Pushes never force (a moved main means start again).
# Group commit (v2): the merger's slots no longer push one by one. Each slot leaves its request in a spool and waits for
# the main lock; whoever takes the lock first fetches main once, builds one merge commit per waiting request on top of
# the previous one (same checks for each, against the tip of the chain), pushes the chain once and writes every slot its
# result. One push for many merges: the push is no longer the ceiling, and main gets far fewer pushes (each push also
# starts the workflows that run on pushes to main). A request whose objects cannot be fetched, or a chain that GitHub
# refuses for any reason other than a moved main, goes back to the slot, which merges alone as before.
# If GitHub refuses a two-parent push (a token that may not add the head's history), the same tree goes in as a
# single-parent commit and the pull request is closed with a pointer to it (one-by-one path only).
# Prints the new commit on success. Exit 2: not merged for a rule (already on main, not shorter), 1: failure.
# Needs: REPO PR HEAD_SHA FPATH MODE (new|replace) TITLE; base/ (a checkout of main whose credentials can push).
set -uo pipefail
# Start of this merge step, before the head check and the per-file lock (which can wait up to 600 s): the request's
# name carries it, so a leader can tell how much of the worker's 1200 s is already gone (request_can_wait).
GM_T0NS=$(date +%s%N)
G="git -C base"
pooled_blob=""
fail() {
  echo "$1" >&2
  # The worker does not have a verified Git object for a pooled request.
  # Leave it in review instead of falling through to an individual API merge.
  [[ -z $pooled_blob || ${2:-1} != 1 ]] || exit 3
  exit "${2:-1}"
}
if [[ -r base/tools/merger_spacing.sh ]]; then
  source base/tools/merger_spacing.sh
elif [[ ${OMA_WRITER_SPACING:-} == 1 ]]; then
  exit 3
else
  writer_transport() { "$@"; }
  writer_pacing_ready() { return 0; }
fi
[[ "$PR" =~ ^[0-9]+$ && "$HEAD_SHA" =~ ^[0-9a-f]{40}$ ]] || fail "bad arguments"
[[ "$MODE" = new || "$MODE" = replace ]] || fail "bad mode"
printf '%s' "$FPATH" | grep -Eq "^(proofs|reductions|statements)/[A-Za-z0-9_.'-]+\.lean$" || fail "bad path"
# the head may not have moved since the check
# The optional narrow advertisement still reads the live remote. Only a complete
# positive reply can replace ls-remote. Shadow mode always uses the ordinary read.
alternate_head=0 current_seen=""
verify_current_head() {
  local policy="${GITHUB_WORKSPACE:-}/base/.github/merger-head-reads"
  local slot="${PWD##*/work_}" mode limit expiry extra start matched=no current narrow=0
  if [[ -n ${GITHUB_WORKSPACE:-} && -r $policy && $slot =~ ^[1-9][0-9]*$ ]] &&
      read -r mode limit expiry extra < "$policy" &&
      [[ ( $mode == use || $mode == shadow ) && -z $extra && $limit =~ ^[1-9][0-9]?$ &&
         $expiry =~ ^[1-9][0-9]{9}$ ]] &&
      (( slot <= limit && ${EPOCHSECONDS:-$(date -u +%s)} < expiry )); then
    start=$(date +%s%3N)
    python3 -I base/tools/verify_writer_head.py --classify-head || narrow=$?
    (( narrow != 0 )) || matched=yes
    if [[ $PR == *0 || $matched == no ]]; then
      echo "$(date -u +%H:%M:%S) writer head: $mode #$PR matched=$matched ms=$(( $(date +%s%3N) - start ))" >> "$GITHUB_WORKSPACE/merger_out.txt"
    fi
    [[ $mode != use || $matched != yes ]] || return 0
  else
    mode=ordinary
  fi
  # Bounded: an unbounded ls-remote held a slot up to 300 s while GitHub throttled (13 Dec). A timeout is a failed
  # read (exit 1, retried), never a moved head.
  if [[ $mode == use && $narrow == 75 && $slot =~ ^([1-9]|1[0-6])$ &&
        ${GH_HOST:-github.com} == github.com && -r base/tools/merger_step_read.sh ]] &&
     (pool_checked_addition); then
    read_slow_group_head || return 1
  else
    current=$(timeout -k 2 30 $G ls-remote origin "refs/pull/$PR/head" 2>/dev/null | cut -f1) || return 1
  fi
  if [[ $mode == shadow && $matched == yes && $current != "$HEAD_SHA" ]]; then
    echo "$(date -u +%H:%M:%S) writer head: shadow disagreement for #$PR" >> "$GITHUB_WORKSPACE/merger_out.txt"
  fi
  [[ $current != "$HEAD_SHA" ]] || return 0
  current_seen=${current:-none}
  # A missing pull ref can outlive a healthy PR for days. A different
  # advertised head always wins. Only ordinary groups can recheck this proof.
  [[ -z $current && $mode == use && ${OMA_WRITER_SPACING:-} == 1 &&
     -z ${OMA_MERGE_ALONE:-} && ! -e "$GITHUB_WORKSPACE/budget_low" ]] || return 1
  [[ $(python3 -I base/tools/verify_writer_head.py --alternate "$PR") == "$HEAD_SHA"$'\t'"refs/pull/$PR/head" ]] || return 1
  alternate_head=1
}
# A checked addition may be in the slot as verified bytes but not as a Git
# object after a transport failure. Let the existing group fetch supply it
# once. Never infer object identity from the PR number or the local path.
pool_checked_addition() {
  local root=${GITHUB_WORKSPACE:-} slot="${PWD##*/work_}" mode limit expiry extra receipt until
  [[ -n $root && ${OMA_WRITER_SPACING:-} == 1 && ${OMA_ORDER_MODE:-} == use &&
     ${OMA_WRITER_READY:-} == yes && -z ${OMA_MERGE_ALONE:-} && $alternate_head == 0 &&
     $MODE == new && $FPATH == proofs/* && $slot =~ ^[1-9][0-9]?$ &&
     ! -e $root/base/.github/merger-filtered-groups && -r $root/base/.github/merger-group-fetch &&
     -r $root/base/.github/merger-writer-receipts && ! -e $root/budget_low ]] &&
    read -r mode limit expiry extra < "$root/base/.github/merger-group-fetch" &&
    [[ $mode == use && -z $extra && $limit =~ ^[1-9][0-9]?$ && $expiry =~ ^[1-9][0-9]{9}$ ]] &&
    read -r receipt until extra < "$root/base/.github/merger-writer-receipts" &&
    [[ $receipt == use && -z $extra && $until =~ ^[1-9][0-9]{9}$ ]] &&
    (( slot <= limit && EPOCHSECONDS >= until && EPOCHSECONDS < expiry )) &&
    [[ -s checked.lean && -f checked.lean && ! -L checked.lean && -f base/$FPATH && ! -L base/$FPATH ]] &&
    cmp -s checked.lean "base/$FPATH" || return 1
  local blob
  blob=$($G hash-object --no-filters --stdin < checked.lean) && [[ $blob =~ ^[0-9a-f]{40}$ ]] || return 1
  pooled_blob=$blob
}
# Snapshot changes while the slow read is in flight revoke this route.
unread_policy_current() {
  local active slots until rest
  [[ ! -e $GITHUB_WORKSPACE/budget_low && -r $policy ]] &&
    read -r active slots until rest < "$policy" &&
    [[ $active == use && $slots == "$limit" && $until == "$expiry" && -z $rest ]] &&
    (( EPOCHSECONDS < expiry ))
}

# Only after the narrow probe timed out without an HTTP response. Run
# the same Git read to completion. A single status byte wakes us immediately
# on the ordinary path. The optional API probe fits inside the last 8 s.
# The two streams stay separate so a partial answer or refusal cannot count
# as silence. A recovered worker can only join a revalidated .pool- group.
read_slow_group_head() {
  local fd result probe="" api_rc=1 status=1
  trap 'rm -f -- gm_head.out gm_head.err' EXIT
  exec {fd}< <(
    rc=0
    timeout -k 2 30 $G ls-remote origin "refs/pull/$PR/head" > gm_head.out 2> gm_head.err || rc=$?
    if (( rc == 0 )); then printf g
    elif (( rc == 124 )); then printf t
    else printf e; fi
  ) || return 1
  if ! IFS= read -r -n 1 -t 22 result <&"$fd"; then
    if [[ -f gm_head.out && ! -s gm_head.out && -f gm_head.err && ! -s gm_head.err ]] &&
       unread_policy_current; then
      GH_HOST=github.com timeout -k 1 6 bash -c '
        declare -F gh >/dev/null && source base/tools/merger_step_read.sh && verified_unread_head
      ' </dev/null >/dev/null 2>&1 &
      probe=$!
    fi
    IFS= read -r -n 1 result <&"$fd" || result=e
  fi
  exec {fd}<&-
  if [[ -n $probe ]]; then
    if [[ $result != t || -s gm_head.out || -s gm_head.err ]]; then
      kill "$probe" 2>/dev/null || :
    fi
    if wait "$probe"; then api_rc=0; fi
  fi
  if [[ $result == g ]]; then
    # Git always wins, including an empty reply (the alternate-head path).
    if current=$(cut -f1 gm_head.out); then status=0; fi
  elif [[ $result == t && -n $probe && -f gm_head.out && ! -s gm_head.out &&
          -f gm_head.err && ! -s gm_head.err ]]; then
    status=3
    if (( api_rc == 0 )) && unread_policy_current && pool_checked_addition; then
      echo "$(date -u +%H:%M:%S) writer head: API confirmed after Git timeouts, group check required" \
        >> "$GITHUB_WORKSPACE/merger_out.txt" || :
      current=$HEAD_SHA
      status=0
    fi
  fi
  rm -f -- gm_head.out gm_head.err
  trap - EXIT
  (( status != 3 )) || fail "Git head unavailable for checked group" 3
  return "$status"
}

verify_current_head || fail "the pull request's head moved (refs/pull/$PR/head: ${current_seen:-unread}, checked $HEAD_SHA)"
if [[ -z $pooled_blob ]] && ! $G --no-lazy-fetch cat-file -e "$HEAD_SHA^{commit}" 2>/dev/null && ! pool_checked_addition; then
  if (( alternate_head )); then
    timeout -k 1 30 $G fetch -q --no-tags --depth 2 origin "refs/pull/$PR/merge" &&
      [[ $($G rev-parse --verify 'FETCH_HEAD^2') == "$HEAD_SHA" ]] || fail "cannot fetch the confirmed head" 3
  else
    $G fetch -q --no-tags --depth 1 origin "refs/pull/$PR/head" || fail "cannot fetch the head"
  fi
fi
if [[ -z $pooled_blob ]]; then
  BLOB=$($G rev-parse "$HEAD_SHA:$FPATH" 2>/dev/null) || fail "the file is not in the head"
fi
# The title goes into a commit on main written by github-actions[bot], the identity tools/site_batch.sh's landings carry
# too (and the single-parent fallback below has their shape). So it is one line: CR, LF and every other control
# character become spaces (a title cannot add a body, a "Receipt:" line or a subject of its own), and a title that
# reads like a site landing ("[site] ...", which tools/verdict_one.sh never merges) gives way to the file's path.
TITLE=$(printf '%s' "${TITLE:-}" | LC_ALL=C tr '\001-\037\177' ' ' | LC_ALL=C sed -E 's/ +/ /g; s/^ //; s/ $//')
shopt -s nocasematch; [[ $TITLE == '[site]'* ]] && TITLE=""; shopt -u nocasematch
MSG="${TITLE:-$FPATH} (#$PR)"
ID=(-c user.name="github-actions[bot]" -c user.email="41898282+github-actions[bot]@users.noreply.github.com")
# one merge of a given file at a time on this runner (the merger works several pull requests at once, oldest first):
# two copies of the same proof never race (nor sit in the same chain), and the one taken first (the older) goes first
exec 9> "/tmp/oma-git-merge-$(printf '%s' "$FPATH" | sha1sum | cut -c1-16).lock"; flock -w 600 9 || fail "file locked"
# One push to main at a time on this runner (global lock, taken after the file lock, always in that order: no deadlock).
exec 8> /tmp/oma-git-merge-main.lock
# What GitHub answers when main moved under a push (start again on the new main). Not "rejected" alone: a refusal such
# as a missing permission also says "[remote rejected] ... main" and retrying it ten times changes nothing.
RACE="fetch first|non-fast-forward|failed to update ref|cannot lock|incorrect old value"
# GitHub's own ref transaction failing ("[remote rejected] main (fatal error in commit_refs)"; 30 Nov from ~22:55, while
# GitHub was degraded). Not a rule and not a policy: the update may even have landed. Confirm main against the commit
# just sent; if it is not there, retry the same request on the live main (a few times) instead of handing a whole group
# back to one-by-one merges or turning a merge into a single-parent commit that closes the pull request.
REFS_FAIL="fatal error in commit_refs"
# A push or fetch that GitHub leaves hanging must not hold the main lock until every waiting slot hits its 900 s limit
# (1 Dec 11:12-11:36: a group push hung ~20 min, every slot timed out, then the push landed). Bounded here; a timed-out
# push is treated like a lost answer: confirmed against live main, else retried or handed back.
PUSH_TIMEOUT=150 FETCH_TIMEOUT=90
# (the push limit follows tools/merger_spacing.sh: MERGER_PUSH_KILL, so writer_transport's kill and this one agree)
if declare -F merger_push_kill >/dev/null; then PUSH_TIMEOUT=$(merger_push_kill); fi
refs_landed() {  # $1: the commit just pushed. True when main is exactly that commit now.
  local live
  live=$(timeout 15 $G ls-remote --refs --heads origin refs/heads/main 2>/dev/null | cut -f1) || return 1
  [[ -n $live && $live == "$1" ]]
}

# Read the remote ref, never a tracking ref or FETCH_HEAD. The narrow
# advertisement avoids downloading the repository's entire ref list.
shared_group_main() {
  local row ref=refs/heads/main
  row=$(python3 -I base/tools/verify_writer_head.py --group "$ref" 2>/dev/null) ||
    row=$(timeout -k 1 6 $G ls-remote --refs --heads origin "$ref" 2>/dev/null) || return 1
  [[ $row =~ ^([0-9a-f]{40})$'\t'refs/heads/main$ ]] || return 1
  printf '%s\n' "${BASH_REMATCH[1]}"
}

# Only after an ambiguous ordinary push. Use the existing installation-token
# grant and exact ref reader, with a hard bound inside the last 8 s pause.
# A different API value never authorizes a retry, an ancestor or a new push.
shared_tip_via_api() {
  [[ ${OMA_WRITER_SPACING:-} == 1 && ${GH_HOST:-github.com} == github.com &&
     $TIP =~ ^[0-9a-f]{40}$ && $TIP != "$MAIN" && -r base/tools/merger_step_read.sh ]] || return 1
  GH_HOST=github.com timeout -k 1 6 bash -c '
    declare -F gh >/dev/null && source base/tools/merger_step_read.sh &&
      row=$(verified_lint_main) && [[ $row == "$1" ]]
  ' _ "$TIP"$'\t'refs/heads/main
}

# GitHub can expose the new main several seconds after a lost push reply.
# All probes are reads. The exact tip proves every member of this chain; so does
# a main that has the tip in its first-parent history (a [site]/[batch] landing
# pushed on top of it within these seconds: 12 Dec 17:40:15Z, 37 members of a
# landed group sent back to review). That main is fetched into a ref of its own
# (bounded); not readable in time: not proven, as before.
shared_push_landed() {
  local delay unread=0 probe
  for delay in 0 4 8; do
    if (( delay == 8 && unread == 2 )); then
      # Two Git probes failed entirely. Overlap one independent read with the
      # existing pause and keep the last Git probe unless the exact tip won.
      shared_tip_via_api 7>&- 8>&- 9>&- </dev/null >/dev/null 2>&1 &
      probe=$!
      sleep "$delay"
      if wait "$probe"; then
        echo "group push: exact main tip confirmed by GitHub API" >&2
        return 0
      fi
    else
      (( delay == 0 )) || sleep "$delay"
    fi
    last_observed_main=$(shared_group_main) || { last_observed_main=""; unread=$(( unread + 1 )); continue; }
    [[ $last_observed_main != "$TIP" ]] || return 0
    [[ $last_observed_main == "$MAIN" ]] && continue
    if [[ ${MERGER_LANDED_ANCESTOR:-1} == 1 && $last_observed_main =~ ^[0-9a-f]{40}$ ]]; then
      landed_in_main; case $? in
        0) return 0 ;;
        1) return 1 ;;   # (a main past MAIN without the tip: not landed; no more probes under the main lock)
      esac
    fi
  done
  return 1
}
# The tip in main's last 200 first-parent commits: commits only (no trees, no blobs), into a bare repo of its own (never
# the slot's shallow checkout, which a fetch could deepen toward the root), removed after. Bounded (30 s).
landed_in_main() {  # 0 landed, 1 not (a main past MAIN without the tip in its last 200), 2 not known now
  local d fp url hk hv rc=2
  url=$($G remote get-url origin 2>/dev/null) || return 2
  # (the checkout's own auth header, as actions/checkout set it: exported in a subshell, never in an argument)
  read -r hk hv < <($G config --local --get-regexp '^http\..*\.extraheader$' 2>/dev/null | tail -1) || :
  d=$(mktemp -d "${RUNNER_TEMP:-/tmp}/oma-landed.XXXXXX") || return 2
  if git init -q --bare "$d" 2>/dev/null &&
     ( if [[ -n ${hk:-} ]]; then export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=$hk GIT_CONFIG_VALUE_0=$hv; fi
       timeout -k 2 30 git -C "$d" fetch -q --no-tags --filter=tree:0 --depth=200 "$url" "+refs/heads/main:refs/heads/main" ) 2>/dev/null &&
     fp=$(git -C "$d" rev-list --first-parent --max-count=200 refs/heads/main 2>/dev/null); then
    # (landed: the tip there. Not landed only when this read is past MAIN (a newer main without the tip); a read at or
    # behind MAIN (a lagging replica) proves nothing: 2, probed again)
    if grep -qxF "$TIP" <<< "$fp"; then rc=0
    elif [[ ${fp%%$'\n'*} != "$MAIN" ]] && grep -qxF "$MAIN" <<< "$fp"; then rc=1; fi
  fi
  rm -rf "$d"
  return "$rc"
}

# The one-by-one merge (v1), used when the group commit hands a request back.
merge_alone() {
  [[ -z $pooled_blob ]] || fail "checked addition needs a confirmed group" 3
  local TRY C OUT MAIN CHANGES TREE RES PRC
  for TRY in 1 2 3 4 5 6 7 8 9 10; do
    flock -w 1200 8 || fail "main locked"
    writer_pacing_ready || fail "writer cooldown" 3
    timeout -k 5 "$FETCH_TIMEOUT" $G fetch -q --no-tags --depth 1 origin main || { flock -u 8; sleep 5; continue; }
    MAIN=$($G rev-parse FETCH_HEAD)
    if $G cat-file -e "$MAIN:$FPATH" 2>/dev/null; then
      [ "$MODE" = replace ] || fail "already on main" 2
      $G show "$MAIN:$FPATH" > gm_old.lean; $G show "$BLOB" > gm_new.lean
      read -r RES _ _ < <(python3 -I base/tools/prooflen.py gm_old.lean gm_new.lean)
      [ "$RES" = shorter ] || fail "not shorter than the proof on main" 2
    fi
    export GIT_INDEX_FILE="$PWD/gm_index"; rm -f "$GIT_INDEX_FILE"
    $G read-tree "$MAIN" && $G update-index --add --cacheinfo "100644,$BLOB,$FPATH" && TREE=$($G write-tree) || fail "cannot build the tree"
    unset GIT_INDEX_FILE
    CHANGES=$($G diff-tree -r --name-status "$MAIN" "$TREE")
    [ "$CHANGES" = "$(printf 'A\t%s' "$FPATH")" ] || [ "$CHANGES" = "$(printf 'M\t%s' "$FPATH")" ] || fail "unexpected change: $CHANGES"
    C=$($G "${ID[@]}" commit-tree "$TREE" -p "$MAIN" -p "$HEAD_SHA" -m "$MSG") || fail "cannot commit"
    if OUT=$(writer_transport timeout -k 5 "$PUSH_TIMEOUT" $G -c push.negotiate=true push -q origin "$C:refs/heads/main" 2>&1); then echo "$C"; exit 0
    else PRC=$?; [[ $PRC == 124 || $PRC == 137 ]] && OUT+=" (push timed out after ${PUSH_TIMEOUT} s)"; fi
    if [[ $OUT == *"push timed out after"* ]]; then
      # Never fall through to the single-parent push after a timeout: the two-parent push may still land.
      if refs_landed "$C"; then echo "$C"; exit 0; fi
      echo "push: timed out, retrying on the live main" >&2
      flock -u 8; sleep 10; continue
    fi
    if [[ $OUT == *"$REFS_FAIL"* ]]; then
      if refs_landed "$C"; then echo "$C"; exit 0; fi
      echo "push: GitHub ref update failed, retrying" >&2
      flock -u 8; sleep 10; continue
    fi
    if printf '%s' "$OUT" | grep -qiE "$RACE"; then
      ! declare -F push_refused_clean >/dev/null || { ! push_refused_clean "$OUT" && ! { declare -F push_refused_lock_race >/dev/null && push_refused_lock_race "$OUT"; }; } || writer_clock_restore || :
      flock -u 8; sleep 1; continue
    fi
    echo "two-parent push refused: ${OUT:0:200}" >&2
    C=$($G "${ID[@]}" commit-tree "$TREE" -p "$MAIN" -m "$MSG") || fail "cannot commit"
    writer_pacing_ready || fail "writer cooldown" 3
    if OUT=$(writer_transport timeout -k 5 "$PUSH_TIMEOUT" $G push -q origin "$C:refs/heads/main" 2>&1) ||
       { PRC=$?; [[ $PRC == 124 || $PRC == 137 ]] && refs_landed "$C"; }; then
      gh api -X PATCH "repos/$REPO/pulls/$PR" -f state=closed >/dev/null 2>&1 || true
      echo "$C"; exit 0
    fi
    printf '%s' "$OUT" | grep -qiE "fetch first|non-fast-forward" && { flock -u 8; sleep 1; continue; }
    declare -F push_refused_lock_race >/dev/null && push_refused_lock_race "$OUT" && { writer_clock_restore || :; flock -u 8; sleep 1; continue; }
    fail "push refused: ${OUT:0:200}"
  done
  fail "main kept moving"
}
[ -n "${OMA_MERGE_ALONE:-}" ] && merge_alone

# --- group commit ---
# A new file already present on the advertised main cannot join this group.
# The cached tree is a hint. A changed or unreadable main goes to the usual
# writer, which applies the rule again under the lock. Replacements need its
# length comparison. Exit 2 also lets the caller recover an earlier own merge.
if [[ $MODE == new ]] &&
   checked_main=$($G rev-parse --verify refs/remotes/origin/main 2>/dev/null || $G rev-parse --verify HEAD 2>/dev/null) &&
   listed=$(GIT_NO_LAZY_FETCH=1 $G ls-tree --name-only "$checked_main" -- "$FPATH" 2>/dev/null) &&
   [[ $listed == "$FPATH" ]] && refs_landed "$checked_main"; then
  fail "already on main" 2
fi
Q=/tmp/oma-merge-spool; mkdir -p "$Q/req" "$Q/res"
RID="$GM_T0NS.$PR.$$"
# Older leaders skip dotfiles. Only a leader that knows how to recheck this
# kind of request may publish it during a rolling upgrade.
(( ! alternate_head )) || RID=".$RID.alt"
# The leader takes this head from this slot's own repository (a local fetch, a fraction of a second) instead of
# fetching it from GitHub again: the ref below points at it, and the request gives the repository's path.
if [[ -n $pooled_blob ]]; then
  RID=".$RID.pool-$pooled_blob"
else
  $G update-ref "refs/oma/req/$PR" "$HEAD_SHA" 2>/dev/null || true
fi
MYREPO=$(cd base && git rev-parse --absolute-git-dir 2>/dev/null || echo -)
MAXCHAIN=${OMA_MAX_CHAIN:-60}
# The request name is published atomically with its mode. A disappearing
# worker cannot make a guarded request look like an ordinary request.
if [[ -n ${GITHUB_WORKSPACE:-} && -r "$GITHUB_WORKSPACE/base/.github/merger-writer-handoff" &&
      ${OMA_ORDER_MODE:-} == use && -n ${OMA_WRITER_TURN:-} ]]; then
  if [[ ${OMA_WRITER_READY:-} == yes && ! -e "$GITHUB_WORKSPACE/budget_low" ]] &&
      source base/tools/merger_handoff.sh && LIMIT=$(handoff_limit "$GITHUB_WORKSPACE" "$(date +%s)" 2>/dev/null); then
    [[ -z $pooled_blob ]] || fail "checked addition needs an ordinary group" 3
    (( ! alternate_head )) || fail "alternate head needs an ordinary group" 3
    if ! { mkdir -p -- "${OMA_WRITER_TURN%/*}" && printf '%s\t%s\n' "$PR" "$FPATH" > "$OMA_WRITER_TURN.tmp" &&
           mv "$OMA_WRITER_TURN.tmp" "$OMA_WRITER_TURN"; }; then
      fail "cannot preserve the writer turn" 3
    fi
    RID+=.handoff
    begin_writer_handoff "$GITHUB_WORKSPACE" "$PWD/writer-waiting" "$LIMIT" || :
  fi
fi
trap 'rm -f -- "$Q/req/.$RID" "$Q/req/$RID" "$Q/req/.rq.$RID" "$Q/req/.t0.$RID" "$Q/res/.alone.$RID" "$PWD/writer-waiting"' EXIT
# When this worker's whole verdict started (tools/verdict_one.sh, under merger_loop.sh's 1200 s timeout): a leader
# keeps an unbuilt request for the next paced group only if that still fits (alone_can_wait). None: never kept so.
[[ ! ${OMA_VERDICT_T0:-} =~ ^[1-9][0-9]{9}$ ]] || printf '%s\n' "$OMA_VERDICT_T0" > "$Q/req/.t0.$RID" || :
REQUEST_SOURCE=$MYREPO
[[ -z $pooled_blob ]] || REQUEST_SOURCE=-
if ! { printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$PR" "$HEAD_SHA" "$FPATH" "$MODE" "$$" \
          "$(printf '%s' "$MSG" | base64 -w0)" "$REQUEST_SOURCE" > "$Q/req/.$RID" &&
       mv "$Q/req/.$RID" "$Q/req/$RID"; }; then
  fail "cannot publish the merge request" 3
fi

# Trusted, expiring rollout for group leaders in work_<slot>. A missing or
# expired instruction uses the established builder on this very same group.
try_group_build() {
  group_builder_enabled "$1" || return 1
  timeout -k 5 "${2:-30}" python3 -I base/tools/group_commits.py "$MAIN" "${3:-$Q/req}" "${REQS[@]}" > gm_results || return 1
  TIP=$(awk -F '\t' '$2 == "OK" {tip=$3} END {print tip}' gm_results)
  [[ "$TIP" =~ ^[0-9a-f]{40}$ ]]
}
group_builder_enabled() {
  local control="${GITHUB_WORKSPACE:-}/base/.github/merger-group-build"
  local slot="${PWD##*/work_}" mode limit expiry extra
  [[ ${#REQS[@]} -ge $1 && -n ${GITHUB_WORKSPACE:-} && -s $control &&
      $slot =~ ^[1-9][0-9]*$ ]] || return 1
  read -r mode limit expiry extra < "$control" || return 1
  [[ $mode == use && -z $extra && $limit =~ ^[1-9][0-9]?$ &&
      $expiry =~ ^[1-9][0-9]{9}$ ]] && (( slot <= limit && ${EPOCHSECONDS:-$(date -u +%s)} < expiry )) || return 1
}

# The original per-request builder also reports individual rule and retry outcomes.
build_group() {
  INDEX_TIP=""
  : > gm_results
  for R in "${REQS[@]}"; do
    IFS=$'\t' read -r P H F M PID B64 SRC < "$Q/req/$R"
    B=$($G rev-parse "$H:$F" 2>/dev/null) || { printf '%s\tALONE\t-\n' "$R" >> gm_results; continue; }
    if $G cat-file -e "$TIP:$F" 2>/dev/null; then
      [ "$M" = replace ] || { printf '%s\tRULE\talready on main\n' "$R" >> gm_results; continue; }
      $G show "$TIP:$F" > gm_old.lean; $G show "$B" > gm_new.lean
      read -r RES _ _ < <(python3 -I base/tools/prooflen.py gm_old.lean gm_new.lean)
      [ "$RES" = shorter ] || { printf '%s\tRULE\tnot shorter than the proof on main\n' "$R" >> gm_results; continue; }
    fi
    if [ "$INDEX_TIP" != "$TIP" ]; then
      rm -f "$IDX"
      GIT_INDEX_FILE="$IDX" $G read-tree "$TIP" || { printf '%s\tALONE\t-\n' "$R" >> gm_results; continue; }
    fi
    # A partial update or a refused commit must rebuild from TIP for the next request.
    INDEX_TIP=""
    TREE=$(GIT_INDEX_FILE="$IDX" $G update-index --add --cacheinfo "100644,$B,$F" && GIT_INDEX_FILE="$IDX" $G write-tree) \
      || { printf '%s\tALONE\t-\n' "$R" >> gm_results; continue; }
    CHANGES=$($G diff-tree -r --name-status "$TIP" "$TREE")
    [ "$CHANGES" = "$(printf 'A\t%s' "$F")" ] || [ "$CHANGES" = "$(printf 'M\t%s' "$F")" ] \
      || { printf '%s\tFAIL\tunexpected change\n' "$R" >> gm_results; continue; }
    C=$(printf '%s' "$B64" | base64 -d | $G "${ID[@]}" commit-tree "$TREE" -p "$TIP" -p "$H") || { printf '%s\tALONE\t-\n' "$R" >> gm_results; continue; }
    printf '%s\tOK\t%s\n' "$R" "$C" >> gm_results; TIP=$C; INDEX_TIP=$C
  done
}

# Waiting workers hold their private Git objects until they receive a result.
# The temporary reader gets the objects by hash and reconfirms every live head.
# Only this builder and its push may read the workers' object directories.
build_from_slots() {
  local stage head ref pair
  local -a refs=()
  for pair in "${pins[@]}"; do refs+=("refs/pull/${pair%% *}/head"); done
  timeout 15 $G ls-remote --refs origin "${refs[@]}" > gm_remote_heads || return 1
  [[ $(wc -l < gm_remote_heads) -eq ${#pins[@]} ]] || return 1
  for pair in "${pins[@]}"; do
    head=${pair#* }; ref="refs/pull/${pair%% *}/head"
    grep -Fqx -- "$head"$'\t'"$ref" gm_remote_heads || return 1
  done
  timeout -k 5 60 $G fetch -q --depth=1 --no-tags origin "+refs/heads/main:refs/oma/main" &&
    MAIN=$($G rev-parse --verify refs/oma/main) || return 1
  stage=$(mktemp -d "$PWD/gm-slots.XXXXXXXX") && git init -q --bare "$stage" &&
    git --git-dir="$stage" config include.path "$MYREPO/config" || return 1
  # The server already owns main and the checked heads. Reproduce the same
  # depth-one boundaries used by the ordinary grouped fetch.
  { echo "$MAIN"; cut -f1 gm_remote_heads; } | sort -u > "$stage/shallow" || return 1
  {
    printf 'update refs/oma/main %s\n' "$MAIN"
    while IFS=$'\t' read -r head ref; do printf 'update %s %s\n' "$ref" "$head"; done < gm_remote_heads
  } | GIT_ALTERNATE_OBJECT_DIRECTORIES="$slot_objects" git --git-dir="$stage" update-ref --stdin || return 1
  T1=$(date +%s.%N)
  GIT_DIR="$stage" GIT_ALTERNATE_OBJECT_DIRECTORIES="$slot_objects" try_group_build "$minimum" || return 1
  push_context=(--no-lazy-fetch --git-dir="$stage")
  push_env=("GIT_ALTERNATE_OBJECT_DIRECTORIES=$slot_objects")
  BUILDER=slots; transfer_note=""
}

transport_retry_mode() {
  local policy="${GITHUB_WORKSPACE:-}/base/.github/merger-transport-retry"
  local slot=$1 mode limit expiry extra
  [[ -n ${GITHUB_WORKSPACE:-} && $slot =~ ^[1-9][0-9]*$ && -r $policy ]] || return 1
  read -r mode limit expiry extra < "$policy" || return 1
  [[ ( $mode == use || $mode == complete ) && -z $extra && $limit =~ ^[1-9][0-9]?$ &&
      $expiry =~ ^[1-9][0-9]{9}$ ]] && (( slot <= limit && ${EPOCHSECONDS:-$(date -u +%s)} < expiry )) || return 1
  printf '%s\n' "$mode"
}

# The caller owns mode and minimum. The ordinary leader uses the same rollout
# decision so it does not prefetch a group intended for the filtered builder.
filtered_group_enabled() {
  [[ ${REQS[*]} != *.pool-* ]] || return 1
  local policy="${GITHUB_WORKSPACE:-}/base/.github/merger-filtered-groups"
  local slot="${PWD##*/work_}" limit until slot_limit extra
  [[ ${#alt_prs[@]} == 0 && ${#REQS[@]} -ge 3 && -n ${GITHUB_WORKSPACE:-} && $slot =~ ^[1-9][0-9]*$ && -r $policy ]] || return 1
  read -r mode limit until slot_limit extra < "$policy" || return 1
  case "$mode" in
    use) [[ -z $slot_limit ]] || return 1; minimum=4 ;;
    use-triples) [[ -z $slot_limit ]] || return 1; minimum=3 ;;
    use-small)
      [[ -z $slot_limit ]] || return 1
      if (( ${#REQS[@]} > 7 )); then
        # Only opted-in recovery leaders can try a larger filtered group.
        (( ${#REQS[@]} <= 16 )) && [[ $(transport_retry_mode "$slot") == complete ]] || return 1
      fi
      minimum=4 ;;
    use-slot-objects)
      [[ $slot_limit =~ ^[1-9][0-9]?$ && $limit =~ ^[1-9][0-9]?$ ]] && (( slot_limit <= limit )) || return 1
      # Other leaders keep their existing filtered transfer.
      (( slot <= slot_limit )) || mode=use
      minimum=4 ;;
    *) return 1 ;;
  esac
  [[ ${#REQS[@]} -ge $minimum && -z $extra && $limit =~ ^[1-9][0-9]?$ &&
      $until =~ ^[1-9][0-9]{9}$ ]] && (( slot <= limit && ${EPOCHSECONDS:-$(date -u +%s)} < until )) || return 1
}

try_filtered_group() {
  local mode minimum r pr head path change pid title src blob source_slot slot_objects="$MYREPO/objects"
  local -a wants=("+refs/heads/main:refs/oma/main") pins=()
  filtered_group_enabled || return 1
  transfer_note=" filtered-fallback"
  local free
  free=$(df -Pm "$PWD" | awk 'NR == 2 {print $4}') || return 1
  [[ $free =~ ^[0-9]+$ ]] && (( free >= 4096 )) || return 1
  git --no-lazy-fetch --version >/dev/null 2>&1 || return 1
  for r in "${REQS[@]}"; do
    IFS=$'\t' read -r pr head path change pid title src < "$Q/req/$r" || return 1
    source_slot=${src#"$GITHUB_WORKSPACE/base_"}
    [[ $pr =~ ^[1-9][0-9]*$ && $head =~ ^[0-9a-f]{40}$ && $source_slot != "$src" &&
        $source_slot =~ ^[1-9][0-9]*/\.git$ ]] || return 1
    pins+=("$pr $head")
    if [[ $mode == use-slot-objects ]]; then
      [[ $src != *:* && -d $src/objects ]] || return 1
      slot_objects+=":$src/objects"
      continue
    fi
    # The submitting slot has already read this blob. Its ID is only a fetch
    # hint. The builder independently resolves head:path and verifies the diff.
    blob=$(git --git-dir="$src" rev-parse --verify "$head:$path") && [[ $blob =~ ^[0-9a-f]{40}$ ]] || return 1
    wants+=("+refs/pull/$pr/head:refs/oma/heads/$pr" "$blob")
  done
  if [[ $mode == use-slot-objects ]]; then
    build_from_slots; return $?
  fi
  if [[ ! -d $stage ]]; then
    git init -q --bare "$stage" &&
      git --git-dir="$stage" config include.path "$MYREPO/config" &&
      git --git-dir="$stage" config remote.origin.promisor true &&
      git --git-dir="$stage" config remote.origin.partialclonefilter blob:none || return 1
  fi
  # 60 s, not 15: GitHub's fetches of main take 22-120 s, so a 15 s limit almost always fell back to the full fetch.
  timeout -k 5 60 git --git-dir="$stage" fetch -q --depth=1 --no-tags --filter=blob:none origin "${wants[@]}" || return 1
  local pin
  for pin in "${pins[@]}"; do
    [[ $(git --git-dir="$stage" rev-parse --verify "refs/oma/heads/${pin%% *}") == "${pin#* }" ]] || return 1
  done
  MAIN=$(git --git-dir="$stage" rev-parse --verify refs/oma/main) || return 1
  T1=$(date +%s.%N)
  GIT_DIR="$stage" try_group_build "$minimum" || return 1
  # Sending a small verified chain must never hydrate an entire partial clone.
  push_context=(--no-lazy-fetch --git-dir="$stage")
  transfer_note=""
  BUILDER=filtered
}

# For two or three requests, one network fetch can finish faster under the
# writer lock than packing the missing heads in separate requesting checkouts.
fetch_small_group() {
  local control="${GITHUB_WORKSPACE:-}/base/.github/merger-small-fetch"
  local slot="${PWD##*/work_}" mode limit expiry extra
  (( ${#REQS[@]} >= 2 && ${#REQS[@]} <= 3 && ${#HEADS[@]} >= 1 && ${#HEADS[@]} <= 2 )) || return 1
  [[ -n ${GITHUB_WORKSPACE:-} && $slot =~ ^[1-9][0-9]*$ && -r $control ]] || return 1
  read -r mode limit expiry extra < "$control" || return 1
  [[ $mode == use && -z $extra && $limit =~ ^[1-9][0-9]?$ && $expiry =~ ^[1-9][0-9]{9}$ ]] &&
    (( slot <= limit && ${EPOCHSECONDS:-$(date -u +%s)} < expiry )) || return 1
  transfer_note=" small-fetch-fallback"
  timeout 15 $G fetch -q --no-tags --depth 1 origin "+refs/heads/main:refs/oma/main" "${HEADS[@]}" 2>/dev/null || return 1
  # A moved remote ref might not have supplied the pinned commit. Let the
  # ordinary fetch recover the exact objects from the requesting checkout.
  local request number head rest
  for request in "${REQS[@]}"; do
    IFS=$'\t' read -r number head rest < "$Q/req/$request" &&
      $G cat-file -e "$head^{commit}" 2>/dev/null || return 1
  done
  transfer_note=" small-fetch"
}

# Each request's pinned head that is not here yet, from the repository of the slot that asked (refs/oma/req/<pr>, set
# there before the request was published), at most ~60 s in all. Only objects arrive: build_group and group_commits.py
# still resolve <pinned head>:<path> themselves and check every commit's diff, so a slot ref that moved leaves its
# request missing (ALONE), never merges another commit.
fetch_missing_from_slots() {
  local R P H F M PID B64 SRC deadline=$(( SECONDS + 60 ))
  for R in "${REQS[@]}"; do
    (( SECONDS < deadline )) || return 0
    IFS=$'\t' read -r P H F M PID B64 SRC < "$Q/req/$R" || continue
    $G cat-file -e "$H^{commit}" 2>/dev/null && continue
    [[ $SRC != - && -d $SRC ]] || continue
    timeout -k 2 20 $G fetch -q --no-tags --depth 1 "file://$SRC" "refs/oma/req/$P" 2>/dev/null || :
  done
}

# Only a pinned, private slot can supply objects. If one slot has gone
# away or changed, its head stays in the ordinary fetch from origin.
slot_pin_matches() {
  local pr=$1 head=$2 src=$3 slot=${3#"$GITHUB_WORKSPACE/base_"} pinned
  [[ $pr =~ ^[1-9][0-9]*$ && $head =~ ^[0-9a-f]{40}$ && $slot != "$src" &&
      $slot =~ ^[1-9][0-9]*/\.git$ && $src != *$'\n'* && $src != *$'\t'* &&
      $(cd "$src/objects" && pwd -P) == "$src/objects" && ! -e $src/objects/info/alternates &&
      -f $src/refs/oma/req/$pr && ! -L $src/refs/oma/req/$pr ]] || return 1
  IFS= read -r pinned < "$src/refs/oma/req/$pr" && [[ $pinned == "$head" ]]
}

# Serve the matching pins together with a single pack negotiation against
# the leader. No slot config, hooks or persistent alternates are installed.
# Failure leaves the original full fetch intact.
fetch_slot_batch() (
  local stage record pr head src actual
  local -a refs=() pins=()
  [[ $MYREPO == /* && $MYREPO != *$'\n'* && -d $MYREPO/objects ]] || return 1
  stage=$(mktemp -d "$PWD/gm-objects.XXXXXXXX") || return 1
  trap 'rm -rf -- "$stage"' EXIT
  git init -q --bare --template= "$stage" || return 1
  # Limit delta search in the disposable local sender only. Leave explicit
  # pack/unpack policies alone and retain the original fetch on uncertainty.
  local -a unpack=()
  local policy='^(fetch\.unpacklimit|transfer\.unpacklimit|pack\.(window|threads|windowmemory))$'
  if (( $# >= 8 && $# <= 11 )); then
    if $G config --get-regexp "$policy" >/dev/null 2>&1; then
      : # Existing policy.
    elif [[ $? == 1 ]]; then
      printf '\n[pack]\n\tthreads = 1\n\twindow = 4\n' >> "$stage/config" || return 1
      unpack=(-c fetch.unpackLimit=8)
    fi
  fi
  # Include the leader first so upload-pack can exclude objects it already has.
  printf '%s\n' "$MYREPO/objects" > "$stage/objects/info/alternates" || return 1
  for record in "$@"; do
    IFS=$'\t' read -r pr head src <<< "$record" || return 1
    printf '%s\n' "$src/objects" >> "$stage/objects/info/alternates" &&
      printf '%s\n' "$head" > "$stage/refs/heads/$pr" &&
      printf '%s\n' "$head" >> "$stage/shallow" || return 1
    refs+=("refs/heads/$pr"); pins+=("$head")
  done
  timeout -k 2 15 $G "${unpack[@]}" fetch -q --depth=1 --no-tags --no-write-fetch-head \
    --no-recurse-submodules "file://$stage" "${refs[@]}" || return 1
  actual=$(printf '%s\n' "${pins[@]}" |
    $G --no-lazy-fetch cat-file --batch-check='%(objectname) %(objecttype)') || return 1
  [[ $actual == "$(printf '%s commit\n' "${pins[@]}")" ]]
)

fetch_group() {
  local verified_main=${1:-} source_ref batch=0 checked=0 objects oid kind
  local -A present=()
  local -a wants=() ready=() remote=()
  if [[ -z $verified_main ]] || ! $G --no-lazy-fetch cat-file -e "$verified_main^{commit}" 2>/dev/null; then
    wants+=("+refs/heads/main:refs/oma/main")
  fi
  if [[ -n $verified_main ]] && group_builder_enabled 4; then
    batch=1
    # One object lookup for the wave. Only exact commit IDs can suppress
    # a transfer. Unreadable requests or an unsupported Git keep the old probe.
    if objects=$(awk -F '\t' 'length($2)==40 && $2 ~ /^[0-9a-f]+$/ {print $2}' "${REQS[@]/#/$Q/req/}" |
        $G --no-lazy-fetch cat-file --batch-check='%(objectname) %(objecttype)' 2>/dev/null); then
      while read -r oid kind; do
        if [[ $oid =~ ^[0-9a-f]{40}$ && $kind == commit ]]; then present[$oid]=1; fi
      done <<< "$objects"
      checked=1
    fi
  fi
  HEADS=(); LOCAL=()
  for R in "${REQS[@]}"; do
    IFS=$'\t' read -r P H F M PID B64 SRC < "$Q/req/$R"
    if (( checked )) && [[ $H =~ ^[0-9a-f]{40}$ ]]; then
      [[ -z ${present[$H]:-} ]] || continue
    else
      $G cat-file -e "$H^{commit}" 2>/dev/null && continue
    fi
    source_ref="refs/pull/$P/head"; [[ $R != *.alt ]] || source_ref=$H
    HEADS+=("$source_ref"); LOCAL+=("$P"$'\t'"${SRC:--}")
    if (( batch )) && slot_pin_matches "$P" "$H" "$SRC" 2>/dev/null; then
      ready+=("$P"$'\t'"$H"$'\t'"$SRC")
    else
      remote+=("$source_ref")
    fi
  done
  if [[ -n $verified_main && -z $transfer_note ]]; then
    if (( ${#wants[@]} + ${#HEADS[@]} == 0 )); then transfer_note=" prefetched"
    else transfer_note=" prefetch-delta"; fi
  fi
  if (( ${#ready[@]} >= 3 )) && fetch_slot_batch "${ready[@]}" 2>/dev/null; then
    transfer_note+=" slot-batch=${#ready[@]}"
    # Keep LOCAL at its original size (>=3) so the small-group branch
    # cannot retry a stale slot or replace an alternate head's exact SHA.
    HEADS=("${remote[@]}")
  fi
  if (( ${#wants[@]} == 0 )) || ! fetch_small_group; then
    # One or two missing heads: take them from the requesting slots' repositories (local, under a second each). More:
    # one batched fetch from GitHub with main below (one round trip, a few seconds), since each local fetch packs out
    # of a 400 MB repository and they run one after another (measured: ~1 s per head, 10-21 s per chain).
    if [ "${#LOCAL[@]}" -le 2 ]; then
      HEADS=()
      for L in "${LOCAL[@]}"; do
        P=${L%%$'\t'*}; SRC=${L#*$'\t'}
        { [ "$SRC" != - ] && [ -d "$SRC" ] && $G fetch -q --no-tags --depth 1 "file://$SRC" "refs/oma/req/$P" 2>/dev/null; } || HEADS+=("refs/pull/$P/head")
      done
    fi
    if (( ${#wants[@]} + ${#HEADS[@]} )) &&
       ! timeout -k 5 "$FETCH_TIMEOUT" $G fetch -q --no-tags --depth 1 origin "${wants[@]}" "${HEADS[@]}" 2>/dev/null; then
      # An unreadable main blocks the group. A missing late head only blocks
      # its own request. Keep the pinned objects already in the leader.
      if (( ${#wants[@]} )); then
        timeout -k 5 "$FETCH_TIMEOUT" $G fetch -q --no-tags --depth 1 origin "${wants[@]}" || return 1
      fi
      fetch_missing_from_slots
    fi
  fi
  if (( ${#wants[@]} )); then
    MAIN=$($G rev-parse --verify refs/oma/main)
  else
    MAIN=$verified_main
  fi
}

# Write only private, bounded ref slots. Their old contents never count as a
# live answer. In particular, fetching objects does not approve a moving head.
fetch_paced_refs() {
  local seconds=$1 namespace=${2:-paced} i
  local -a specs=()
  for i in "${!group_refs[@]}"; do
    specs+=("+${group_refs[i]}:refs/oma/$namespace/$i")
  done
  timeout -k 1 "$seconds" $G fetch -q --atomic --no-tags --no-write-fetch-head --refmap= --depth=1 origin "${specs[@]}"
}

# Reconcile the final spool with live refs, including arrivals after prefetch.
# If the advertisement is unavailable, a successful atomic fetch supplies the
# same evidence. A failed read cannot turn cached objects into merge decisions.
confirm_paced_refs() {
  local sha ref i request pr head rest
  local -A live=()
  local -a eligible=() moved=()
  # Exit 75 means the second read was already spent on an exact Git v2
  # advertisement. All other failures retain the ordinary Git fallback.
  local read_status=0
  python3 -I base/tools/verify_writer_head.py --paced-group "${group_refs[@]}" > gm_live_refs || read_status=$?
  if { (( read_status == 0 )) && [[ -s gm_live_refs ]]; } ||
      { (( read_status != 75 )) && timeout -k 1 12 $G ls-remote --refs origin "${group_refs[@]}" > gm_live_refs; }; then
    while read -r sha ref; do
      [[ $sha =~ ^[0-9a-f]{40}$ && $ref =~ ^(refs/heads/main|refs/pull/[0-9]+/head)$ ]] && live[$ref]=$sha
    done < gm_live_refs
  else
    if ! fetch_paced_refs "$FETCH_TIMEOUT"; then
      confirm_oldest_paced_refs
      return $?
    fi
    transfer_note=" refetched"
    # Resolve all private slots in one process after this successful
    # atomic fetch. Check each exact name, count and nonzero object ID.
    local data row
    local -a slots=() lines=()
    for i in "${!group_refs[@]}"; do slots+=("refs/oma/paced/$i"); done
    (( ${#slots[@]} )) || return 1
    data=$($G --no-lazy-fetch show-ref --verify "${slots[@]}") || return 1
    mapfile -t lines <<< "$data"
    (( ${#lines[@]} == ${#slots[@]} )) || return 1
    for i in "${!group_refs[@]}"; do
      row=${lines[i]}
      sha=${row:0:40}
      [[ $sha =~ ^[0-9a-f]{40}$ && $sha != 0000000000000000000000000000000000000000 &&
         $row == "$sha refs/oma/paced/$i" ]] || return 1
      live[${group_refs[i]}]=$sha
    done
  fi
  MAIN=${live[refs/heads/main]:-}
  [[ $MAIN =~ ^[0-9a-f]{40}$ ]] || return 1
  for request in "${REQS[@]}"; do
    IFS=$'\t' read -r pr head rest < "$Q/req/$request" || return 1
    # Alternate heads use independent live evidence immediately before push.
    if [[ $request == *.alt || ${live[refs/pull/$pr/head]:-} == "$head" ]]; then
      eligible+=("$request")
    else
      moved+=("$request")
    fi
  done
  if (( ${#moved[@]} )); then finish_group DEFER "${moved[@]}"; fi
  REQS=("${eligible[@]}")
}

# When the full live read and its atomic Git fallback fail, give the oldest
# ordinary requests one short read. Every selected head and main must match
# fresh evidence. Later requests keep their individual deadlines and retries.
confirm_oldest_paced_refs() {
  local count=${#REQS[@]} n sha ref r pr head rest
  local -A live=()
  (( ordinary_turn && ! prefix_tried && count >= 4 && ! ${#alt_prs[@]} )) &&
    OMA_ORDINARY_GROUP_TURN=1 ordinary_group_clock_enabled "$(date +%s)" || return 1
  prefix_tried=1
  n=$((count / 2))
  (( n <= 8 )) || n=8
  # One final Git advertisement in the existing eight-second window. For
  # ordinary waves larger than twice the old prefix, ask for the remaining
  # exact refs too. A missing or changed head ends the prefix. Never join
  # partial advertisements or let a newer request jump past a gap.
  local probe=$n minimum=$n i recovered=0
  if (( count >= 17 && count <= 47 && ${#group_refs[@]} == count + 1 )) &&
     [[ ${OMA_WRITER_SPACING:-} == 1 && -n ${GITHUB_WORKSPACE:-} &&
        ! -e $GITHUB_WORKSPACE/budget_low && ! -e $GITHUB_WORKSPACE/writer-block-main ]] &&
     group_builder_enabled 4; then
    probe=$count
  fi
  if ! python3 -I base/tools/verify_writer_head.py --group "${group_refs[@]:0:probe+1}" > gm_live_prefix; then
    if (( probe > minimum )); then log_prefix_probe "$count" 0 unavailable; fi
    return 1
  fi
  while read -r sha ref; do
    [[ $sha =~ ^[0-9a-f]{40}$ && $sha != 0000000000000000000000000000000000000000 &&
       $ref =~ ^(refs/heads/main|refs/pull/[1-9][0-9]*/head)$ && -z ${live[$ref]+set} ]] || return 1
    live[$ref]=$sha
  done < gm_live_prefix
  [[ -n ${live[refs/heads/main]:-} ]] || return 1
  for (( i=0; i<probe; i++ )); do
    r=${REQS[i]}
    IFS=$'\t' read -r pr head rest < "$Q/req/$r" &&
      [[ $pr =~ ^[1-9][0-9]*$ && $head =~ ^[0-9a-f]{40}$ &&
         ${group_refs[i+1]:-} == "refs/pull/$pr/head" && ${live[refs/pull/$pr/head]:-} == "$head" ]] || break
  done
  if (( probe > minimum )); then
    if (( i >= minimum )); then recovered=$i; fi
    log_prefix_probe "$count" "$recovered" answered
  fi
  (( i >= minimum )) || return 1
  n=$i
  local -a prefix=("${REQS[@]:0:n}") tail=("${REQS[@]:n}")
  if (( ${#tail[@]} )); then
    REQS=("${tail[@]}")
    retry_shared_group full-refs-unavailable
  fi
  REQS=("${prefix[@]}")
  MAIN=${live[refs/heads/main]}
  transfer_note=" verified-prefix=$n/$count"
}

# Only counts from this one response. Subsequent object and publication
# checks still apply. Never write a probe diagnostic to the worker result.
log_prefix_probe() {
  local log="${GITHUB_WORKSPACE:-}/merger_out.txt"
  [[ -n ${GITHUB_WORKSPACE:-} && -f $log ]] || return 0
  printf '%s group recovery: requests=%d matched=%d result=%s\n' \
    "$(date -u +%H:%M:%S)" "$1" "$2" "$3" >> "$log" || :
}

# An unavailable alternate ref defers only that review. Rebuild its peers
# on the next pass before publishing any result based on the old group.
recheck_alternate_heads() {
  local request pr head rest sha ref
  local -A live=()
  local -a deferred=()
  if [[ ${OMA_WRITER_SPACING:-} == 1 && ! -e $GITHUB_WORKSPACE/budget_low ]] &&
      python3 -I base/tools/verify_writer_head.py --alternate "${alt_prs[@]}" > gm_alt_refs; then
    while IFS=$'\t' read -r sha ref; do
      [[ $sha =~ ^[0-9a-f]{40}$ && $ref =~ ^refs/pull/[1-9][0-9]*/head$ ]] && live[$ref]=$sha
    done < gm_alt_refs
  fi
  for request in "${REQS[@]}"; do
    [[ $request == *.alt ]] || continue
    IFS=$'\t' read -r pr head rest < "$Q/req/$request" || return 1
    [[ ${live[refs/pull/$pr/head]:-} == "$head" ]] || deferred+=("$request")
  done
  (( ${#deferred[@]} )) || return 0
  finish_group DEFER "${deferred[@]}"
  return 1
}

# Retain one bounded diagnostic when a group hands requests back to individual
# writers. The worker clears its private Git log before its next review.
log_individual_fallback() {
  local log="${GITHUB_WORKSPACE:-}/merger_out.txt" slot="${PWD##*/work_}"
  [[ -n ${GITHUB_WORKSPACE:-} && -f $log && $slot =~ ^[1-9][0-9]*$ ]] || return 0
  printf '%s writer fallback: %d/%d individual, slot=%s, builder=%s, reason=%s\n' \
    "$(date -u +%H:%M:%S)" "$1" "${#REQS[@]}" "$slot" "$BUILDER" "$2" >> "$log" || :
}

# A group push refused for transport ("timed out", "RPC failed", "hung up") that did not land on main used to hand the
# whole group back to merge_alone: one unpaced push per merge, one after another under the main lock (~12 s each).
# Now, and only for that reason, the group can stay in the spool for the next paced leader instead, all or nothing:
# either every merge the push carried can wait and nothing at all goes alone (the spacing clock is stamped), or nothing
# is kept and nothing is stamped, exactly as before. A merge handed back alone therefore never waits behind a gap this
# starts. Attempts exhausted by a moving main (review_vote.py commits), refused pushes and handed-off groups are
# unchanged. A chain that lands late is found by the next leader's fetch (RULE "already on main" or "not shorter"),
# and verdict_one.sh then credits the pull request's own landed commit.
# A request can wait when, measured from the start of its git_merge.sh (its name), the ~90 s its worker spent before
# that, the gap, one more full attempt by the next leader (fetch, push, check) and 120 s for a merge alone still fit
# inside the worker's 1200 s limit: age + gap < 720 s. At a 720 s gap nothing can wait, so nothing is kept (the push
# gap file decides whether this ever applies). Each request is kept at most once (.rq marker), so a second transport
# failure hands it back as before.
request_can_wait() {  # $1: request name, "<epoch ns>.<pr>.<pid>[.handoff]"
  local born=${1#.} now
  born=${born:0:10}; now=$(date +%s)
  [[ $born =~ ^[1-9][0-9]{9}$ && ${gap:-} =~ ^[0-9]+$ && ! -e "$Q/req/.rq.$1" ]] &&
    (( now - born + 90 + 10#$gap + FETCH_TIMEOUT + PUSH_TIMEOUT + 30 + 120 < 1200 ))
}
# Writer spacing: can request $1 wait for the next paced turn? Timed from its worker's whole verdict (.t0, its
# OMA_VERDICT_T0), with the gap still to run on the shared clock (and a reserved next turn, as retry_shared_group).
alone_can_wait() {
  local gap now reserved t0
  [[ ! -e "$Q/req/.rq.$1" ]] && { read -r t0 < "$Q/req/.t0.$1"; } 2>/dev/null && [[ $t0 =~ ^[1-9][0-9]{9}$ ]] || return 1
  now=$(date +%s) && gap=$(writer_gap_remaining "$now") && [[ $gap =~ ^-?[0-9]+$ ]] || return 1
  (( gap > 0 )) || gap=0
  if [[ -e $GITHUB_WORKSPACE/writer-next-push ]]; then
    read -r reserved < "$GITHUB_WORKSPACE/writer-next-push" && [[ $reserved =~ ^[0-9]{1,10}$ ]] || return 1
    (( reserved - now <= gap )) || gap=$((reserved - now))
  fi
  # the verdict's age, the gap, one more full attempt by the next leader (fetch, push, check), 120 s spare, inside 1200
  (( now - t0 + gap + FETCH_TIMEOUT + PUSH_TIMEOUT + 30 + 120 < 1200 ))
}
# True while a request handed back alone may still need the main lock: its result is unread, or its worker (alive,
# the pid in its name) marked that it went to merge_alone.
alone_pending() {
  local f name s
  for f in "$Q"/res/[0-9]* "$Q"/res/.alone.*; do
    [[ -f $f ]] || continue
    name=${f##*/}
    if [[ $name == .alone.* ]]; then
      name=${name#.alone.}
    else
      s=; IFS=$'\t' read -r s _ < "$f" 2>/dev/null
      case "$s" in OK|JOURNALED|RULE|DEFER|FAIL) continue ;; esac
    fi
    name=${name#*.*.}; name=${name%%.*}
    [[ $name =~ ^[1-9][0-9]*$ ]] && kill -0 "$name" 2>/dev/null && return 0
  done
  return 1
}
group_can_wait() {  # holding the main lock, after a transport refusal that did not land; reads gm_results
  local r s x ok=0
  alone_pending && return 1
  while IFS=$'\t' read -r r s x; do
    case "$s" in
      OK) request_can_wait "$r" || return 1; ok=$((ok + 1)) ;;
      RULE|FAIL) ;;
      *) return 1 ;;
    esac
  done < gm_results
  (( ok > 0 ))
}
log_group_requeue() {
  local log="${GITHUB_WORKSPACE:-}/merger_out.txt" slot="${PWD##*/work_}"
  [[ -n ${GITHUB_WORKSPACE:-} && -f $log && $slot =~ ^[1-9][0-9]*$ ]] || return 0
  printf '%s writer requeue: %d/%d kept for the next paced group, slot=%s, builder=%s, reason=%s\n' \
    "$(date -u +%H:%M:%S)" "$1" "${#REQS[@]}" "$slot" "$BUILDER" "$2" >> "$log" || :
}

log_race_retry() {
  local log="${GITHUB_WORKSPACE:-}/merger_out.txt" slot="${PWD##*/work_}"
  [[ -n ${GITHUB_WORKSPACE:-} && -f $log ]] || return 0
  printf '%s writer race: main moved under the push, rebuilding at once (try %s), slot=%s, requests=%d\n' \
    "$(date -u +%H:%M:%S)" "$1" "$slot" "${#REQS[@]}" >> "$log" || :
}

# Keep the original file turn when a fresh publication attempt fits inside
# this worker's deadline. One expired or previously retried row must not
# discard its peers. Rebuild every retained result on fresh main and heads.
retry_shared_group() {
  local reason=$1 r now gap reserved
  local -a keep=() defer=()
  if [[ -e $GITHUB_WORKSPACE/writer-block-main ]] ||
      ! now=$(date +%s) || ! gap=$(writer_gap_remaining "$now") || [[ ! $gap =~ ^-?[0-9]+$ ]]; then
    finish_group DEFER
    return
  fi
  (( gap > 0 )) || gap=0
  if [[ -e $GITHUB_WORKSPACE/writer-next-push ]]; then
    if ! read -r reserved < "$GITHUB_WORKSPACE/writer-next-push" || [[ ! $reserved =~ ^[0-9]{1,10}$ ]]; then
      finish_group DEFER
      return
    fi
    (( reserved - now <= gap )) || gap=$((reserved - now))
  fi
  for r in "${REQS[@]}"; do
    if request_can_wait "$r" && : > "$Q/req/.rq.$r"; then keep+=("$r")
    else defer+=("$r"); fi
  done
  if (( ${#defer[@]} )); then finish_group DEFER "${defer[@]}"; fi
  log_group_requeue "${#keep[@]}" "$reason"
}

# The filtered checkout owns the verified merge commits and changed trees. Fetch
# their existing parents into the ordinary checkout and copy only the new Git
# objects across. The retry can then send the exact same tip from a full store.
prepare_complete_push() (
  set -o pipefail
  local free
  free=$(df -Pm "$PWD" | awk 'NR == 2 {print $4}') || return 1
  [[ $free =~ ^[0-9]+$ ]] && (( free >= 4096 )) || return 1
  timeout 25 $G fetch -q --no-tags --no-write-fetch-head --depth=1 origin "${refs[@]}" || return 1
  printf '%s\n' "$TIP" "^$MAIN" "${exclude_heads[@]}" |
    timeout 15 env "${push_env[@]}" $G "${push_context[@]}" pack-objects --revs --stdout |
    timeout 15 $G index-pack --stdin >/dev/null
)

# A transport failure can arrive before or after the receiver updates main.
# Under the writer lock, confirm this exact chain or retry that same chain once.
# A different main or submitted head always takes the usual fallback.
recover_group_transport() {
  local slot="${PWD##*/work_}" mode request pr head rest lookup live
  local -a refs=(refs/heads/main) pins=() exclude_heads=()
  local pass retry_note=" retried-push"
  [[ $BUILDER == filtered ]] && mode=$(transport_retry_mode "$slot") || return 1
  # "403" only as git and curl print it: a bare *403* also matched object ids and temporary paths in the output.
  case "$OUT" in *"error: 403"*|*"HTTP 403"*|*"HTTP 429"*|*"remote rejected"*|*"unpack failed"*|*"non-fast-forward"*|*"protected branch"*) return 1 ;; esac
  case "$OUT" in *"RPC failed"*|*"hung up unexpectedly"*|*"timed out"*) ;; *) return 1 ;; esac
  for request in "${REQS[@]}"; do
    IFS=$'\t' read -r pr head rest < "$Q/req/$request" || return 1
    [[ $pr =~ ^[1-9][0-9]*$ && $head =~ ^[0-9a-f]{40}$ ]] || return 1
    refs+=("refs/pull/$pr/head"); pins+=("$head"$'\t'"refs/pull/$pr/head"); exclude_heads+=("^$head")
  done
  # Check again after fetching full objects. The first attempt may have reached
  # GitHub during the fetch, or a contributor may have changed their head.
  for pass in 1 2; do
    lookup=$(timeout 6 $G ls-remote --refs origin "${refs[@]}") || return 1
    live=$(awk -F'\t' '$2 == "refs/heads/main" {print $1}' <<< "$lookup")
    if [[ $live == "$TIP" ]]; then transfer_note=" confirmed-push"; return 0; fi
    [[ $live == "$MAIN" ]] || return 1
    for head in "${pins[@]}"; do grep -Fqx -- "$head" <<< "$lookup" || return 1; done
    if [[ $mode != complete || $pass == 2 ]] || (( ${#REQS[@]} < 8 )); then break; fi
    prepare_complete_push || return 1
    push_context=(--no-lazy-fetch); push_env=(); retry_note=" complete-retry"
  done
  # Never rebuild or force: even a delayed first push and this retry can only
  # publish one set of commits. Recheck main if the second reply is lost too.
  [[ $(transport_retry_mode "$slot") == "$mode" ]] || return 1
  if timeout 15 env "${push_env[@]}" $G "${push_context[@]}" -c push.negotiate=true push -q origin "$TIP:refs/heads/main" >/dev/null 2>&1; then
    transfer_note=$retry_note; return 0
  fi
  lookup=$(timeout 6 $G ls-remote --refs --heads origin refs/heads/main) || return 1
  [[ $lookup == "$TIP"$'\t'refs/heads/main ]] || return 1
  transfer_note=" confirmed-push"
}

group_receipt_mode() {
  local control="${GITHUB_WORKSPACE:-}/base/.github/merger-writer-receipts" mode expiry extra
  [[ -n ${GITHUB_WORKSPACE:-} && -r $control ]] && read -r mode expiry extra < "$control" || return 1
  [[ $mode == use && -z $extra && $expiry =~ ^[1-9][0-9]{9}$ ]] &&
    (( ${EPOCHSECONDS:-$(date -u +%s)} < expiry ))
}

# Publish the exact verified chain and its independent recovery record together.
# No alternate writer can interpret a lost answer as a definite failure.
publish_group_receipt() {
  local handoff=$1 receipt repo="$PWD/base" ref=refs/heads/merger-writer-receipts
  group_receipt_mode || return 1
  receipt=$(timeout -k 2 28 python3 -I base/tools/group_receipt.py prepare "$repo" "$Q/req" gm_results "$MAIN" "$TIP") || return 1
  [[ $receipt =~ ^[0-9a-f]{40}$ ]] && group_receipt_mode || return 1
  if (( handoff )); then
    guard_handoff_group || return 1
  fi
  group_receipt_mode || return 1
  if (( handoff )); then
    handoff_limit "$GITHUB_WORKSPACE" "$(date +%s)" >/dev/null || return 1
  fi
  # The verified first-parent chain starts at MAIN. This lease requires that
  # exact base on the server, so the update can only be a fast-forward.
  # Record the attempt before opening transport. A lost response or timeout
  # must not let the next leader immediately start another push.
  [[ ${OMA_WRITER_SPACING:-} == 1 ]] || date +%s > /tmp/oma-last-group-push || return 1
  if OUT=$(writer_transport timeout -k 5 35 $G -c push.negotiate=true push -q --atomic "--force-with-lease=refs/heads/main:$MAIN" origin \
        "$TIP:refs/heads/main" "$receipt:$ref" 2>&1); then
    transfer_note=" journaled"
    return 0
  fi
  if timeout -k 2 10 python3 -I base/tools/group_receipt.py confirm "$repo" "$receipt"; then
    transfer_note=" journal-confirmed"
    return 0
  fi
  [[ ${OMA_WRITER_SPACING:-} == 1 ]] || date +%s > /tmp/oma-last-group-push
  return 1
}

guard_handoff_group() {
  source base/tools/merger_handoff.sh &&
    handoff_limit "$GITHUB_WORKSPACE" "$(date +%s)" >/dev/null || return 1
  timeout -k 2 20 python3 -I base/tools/publication_guard.py "$PWD/base" "$REPO" "$MAIN" \
    "$Q/req" gm_results "$GITHUB_WORKSPACE" "${REQS[@]}"
}

# Only the publication leader removes abandoned requests. The prefetcher just
# takes a snapshot; another version of the writer may still be using the spool.
read_group() {
  local action=$1 r pr head file change pid rest is_handoff
  REQS=(); alt_prs=(); group_refs=(refs/heads/main); handoff_request=0
  # Sort all formats by the original request timestamp. All other dotfiles
  # are temporary files or retry markers and have never been admitted.
  for r in $(ls -A "$Q/req" 2>/dev/null | awk '/^[^.]/ {print $0, $0}
      /^\.[0-9]+\.[0-9]+\.[0-9]+\.(alt|pool-[0-9a-f]+)$/ {print substr($0,2), $0}' |
      LC_ALL=C sort | head -n "$MAXCHAIN" | cut -d' ' -f2); do
    if ! IFS=$'\t' read -r pr head file change pid rest < "$Q/req/$r" 2>/dev/null || ! kill -0 "$pid" 2>/dev/null; then
      [[ $action != prune ]] || rm -f "$Q/req/$r"
      continue
    fi
    is_handoff=0; [[ $r != *.handoff ]] || is_handoff=1
    if (( ${#REQS[@]} == 0 )); then handoff_request=$is_handoff; fi
    (( is_handoff == handoff_request )) || break
    REQS+=("$r")
    if [[ $r == *.alt ]]; then alt_prs+=("$pr"); else group_refs+=("refs/pull/$pr/head"); fi
    if (( handoff_request && ${#REQS[@]} == 32 )); then break; fi
  done
}

# A speculative chain is private to the waiting leader. It can be reused
# only as the identical oldest prefix on the same freshly advertised main.
# No result, receipt or remote ref is written while preparing it.
early_names=(); early_main=""; early_tip=""
prepare_paced_prefix() {
  local deadline=$1 MAIN TIP slack
  (( ${#early_names[@]} == 0 && ${#REQS[@]} >= 4 && ! handoff_request )) || return 0
  group_builder_enabled 4 || return 0
  slack=$(( deadline - $(date +%s) - 6 ))
  (( slack >= 5 )) || return 0
  (( slack <= 30 )) || slack=30
  MAIN=$($G rev-parse --verify 'refs/oma/paced/0^{commit}') || return 0
  local -a files=("${REQS[@]/#/$Q/req/}")
  # Build and hash the same private copy, even if a worker replaces its row.
  mkdir -p gm_early.rows && cp -- "${files[@]}" gm_early.rows/ &&
    (cd gm_early.rows && sha256sum -- "${REQS[@]}") > gm_early.manifest &&
    try_group_build 4 "$slack" "$PWD/gm_early.rows" && mv gm_results gm_early.results || return 0
  early_names=("${REQS[@]}"); early_main=$MAIN; early_tip=$TIP
}

use_paced_prefix() {
  local n=${#early_names[@]} i tip=$early_tip
  (( n > 0 && n <= ${#REQS[@]} )) && [[ $MAIN == "$early_main" ]] && group_builder_enabled 4 || return 1
  for (( i=0; i<n; i++ )); do [[ ${REQS[i]} == "${early_names[i]}" ]] || return 1; done
  local manifest=$PWD/gm_early.manifest
  (cd "$Q/req" && sha256sum --check --status "$manifest") || return 1
  local -a tail=("${REQS[@]:n}")
  if (( ${#tail[@]} )); then
    # The suffix checks its changes against the last verified prefix commit.
    # Keep the original MAIN and full request list for publication and recovery.
    ( REQS=("${tail[@]}"); MAIN=$early_tip; TIP=$MAIN
      if ! try_group_build 4; then TIP=$MAIN; build_group; fi
      printf '%s\n' "$TIP" > gm_suffix.tip
    ) && read -r tip < gm_suffix.tip && [[ $tip =~ ^[0-9a-f]{40}$ ]] &&
      cat gm_early.results gm_results > gm_combined && mv gm_combined gm_results || return 1
  else
    cp gm_early.results gm_results || return 1
  fi
  TIP=$tip
  reused=$n
}

# A late wave of pinned heads can use the same local transfer as fetch_group
# while still outside the main lock. Require every extra head, in order, and
# leave time for the original remote fetch after a 15s timeout + 2s grace.
# This only warms objects. confirm_paced_refs still checks all live heads.
prefetch_growth_slots() {
  local deadline=$1 i pr head file mode pid note src ref
  local -a pins=()
  [[ ${OMA_WRITER_SPACING:-} == 1 ]] &&
    (( ! handoff_request && ${#additions[@]} >= 3 && ${#additions[@]} <= 11 &&
       ${#REQS[@]} + 1 == ${#group_refs[@]} )) && group_builder_enabled 4 || return 1
  for i in "${!REQS[@]}"; do
    ref=${group_refs[i+1]}
    [[ -z ${warmed[$ref]+yes} ]] || continue
    IFS=$'\t' read -r pr head file mode pid note src < "$Q/req/${REQS[i]}" || return 1
    [[ $ref == "refs/pull/$pr/head" && $ref == "${additions[${#pins[@]}]:-}" ]] &&
      slot_pin_matches "$pr" "$head" "$src" || return 1
    pins+=("$pr"$'\t'"$head"$'\t'"$src")
  done
  (( ${#pins[@]} == ${#additions[@]} && deadline - $(date +%s) >= 24 )) || return 1
  fetch_slot_batch "${pins[@]}"
}

# Fetch early arrivals once. If a second wave arrives before the turn, use
# the remaining idle time for one delta fetch. One or two late heads already
# have a cheap local-slot path. Final publication always rereads the live refs.
prefetch_paced_batch() {
  local deadline=$1 first_count=${#REQS[@]} remaining ref mode minimum
  local handoff_request=${handoff_request:-0}
  local -A warmed=()
  for ref in "${group_refs[@]}"; do warmed[$ref]=1; done
  remaining=$(( deadline - $(date +%s) ))
  (( remaining >= 5 )) && fetch_paced_refs "$(( remaining - 2 ))" || return 1
  prepare_paced_prefix "$deadline"
  (( first_count + 3 <= MAXCHAIN )) || return 0
  local -a REQS group_refs queued additions alt_prs
  while (( (remaining = deadline - $(date +%s)) >= 5 )); do
    [[ ! -f $Q/res/${RID:-} ]] || break
    if [[ ${OMA_WRITER_SPACING:-} == 1 && -e $GITHUB_WORKSPACE/writer-block-main ]]; then break; fi
    queued=("$Q"/req/[0-9]*)
    for ref in "$Q"/req/.[0-9]*.pool-*; do [[ ! -f $ref ]] || queued+=("$ref"); done
    if [[ ${OMA_WRITER_SPACING:-} == 1 ]] && (( ${#queued[@]} >= ${MERGER_EARLY_MIN_GROUP:-36} )) &&
        shared_turn_ready; then
      break   # a full wave: the early turn is open now (lead() rebuilds from these prefetched refs)
    fi
    if (( ${#queued[@]} >= first_count + 3 )); then
      read_group snapshot
      (( ! handoff_request )) && ! filtered_group_enabled || break
      additions=()
      for ref in "${group_refs[@]}"; do
        [[ -n ${warmed[$ref]+yes} ]] || additions+=("$ref")
      done
      if (( ${#additions[@]} >= 3 )); then
        if prefetch_growth_slots "$deadline"; then
          prepare_paced_prefix "$deadline"
        else
          group_refs=("${additions[@]}")
          remaining=$(( deadline - $(date +%s) ))
          if (( remaining >= 5 )) && fetch_paced_refs "$(( remaining - 2 ))" paced-growth; then
            prepare_paced_prefix "$deadline"
          fi
        fi
        break
      fi
    fi
    sleep 2
  done
  return 0
}

# In shared mode only one ordinary worker warms its own checkout. It keeps
# the ordinary leadership lock through its turn, never the main lock while
# waiting or prefetching. The publisher remains free to take a reserved turn.
# The turn lead() takes: the plain one (previous push end + gap), or the early one (previous start + gap) for a
# full wave of at least MERGER_EARLY_MIN_GROUP (36) ordinary requests. 12 Dec 05:11-06:15Z: 4 of 11 pushes took
# the early turn with 3-24 requests while the slots that the previous push freed were still refilling (full waves
# averaged 46), stranding PRs ready 15-90 s later for a whole cycle. MERGER_EARLY_MIN_GROUP=1: the old rule.
shared_turn_ready() {
  [[ ${OMA_ORDINARY_GROUP_TURN:-} == 1 ]] || { writer_pacing_ready; return; }
  OMA_ORDINARY_GROUP_TURN=0 writer_pacing_ready && return 0
  writer_pacing_ready || return 1
  local -a REQS group_refs alt_prs
  local handoff_request mode minimum
  read_group snapshot
  (( ! handoff_request && ${#REQS[@]} >= ${MERGER_EARLY_MIN_GROUP:-36} ))
}

prefetch_shared_turn() {
  local now remaining next_probe=0 considered=0 handoff_request mode minimum turn_clock
  local -a REQS group_refs alt_prs
  local OMA_ORDINARY_GROUP_TURN=1
  if [[ $RID == *.handoff ]] || group_receipt_mode; then OMA_ORDINARY_GROUP_TURN=0; fi
  # A prefetch made for this same turn still counts when this worker comes back (lead() found the group too small
  # for the early turn): its refs are confirmed live again before the push (confirm_paced_refs).
  turn_clock=$(cat "${OMA_WRITER_CLOCK:-/tmp/oma-last-group-push}" 2>/dev/null) || turn_clock=
  if [[ -z $turn_clock || ${shared_paced_clock:-} != "$turn_clock" ]]; then shared_paced=0; fi
  shared_paced_clock=$turn_clock
  (( ! shared_paced )) || considered=1
  declare -F writer_gap_remaining >/dev/null || return 0
  while [[ ! -f $Q/res/$RID && ! -e $GITHUB_WORKSPACE/writer-block-main ]] && ! shared_turn_ready; do
    now=$(date +%s) && remaining=$(writer_gap_remaining "$now") || return 0
    # the early turn has passed with a small group: prefetch against the plain turn
    if (( remaining <= 0 )); then remaining=$(OMA_ORDINARY_GROUP_TURN=0 writer_gap_remaining "$now") || return 0; fi
    if (( ! considered && now >= next_probe && remaining >= 5 && remaining <= FETCH_TIMEOUT + 2 )); then
      read_group snapshot
      if (( ${#REQS[@]} && ! handoff_request )) && ! filtered_group_enabled; then
        # Only one network prefetch per turn. A small filtered group can
        # outgrow its policy while waiting, in which case it needs this path.
        considered=1
        if prefetch_paced_batch "$(( now + remaining ))" 2>/dev/null; then shared_paced=1; fi
      else
        next_probe=$((now + 8))
      fi
    fi
    sleep 2
  done
}

# Check the actual pinned tree and locally available blob before any builder
# (including a speculative prefix) may use them. Defer missing objects, changed files,
# non-regular entries and incomplete rows, retaining verified siblings.
verify_pooled_additions() {
  local r pr head file change pid title src blob entry
  local -a eligible=() retry=()
  for r in "${REQS[@]}"; do
    if [[ $r == *.pool-* ]]; then
      blob=${r##*.pool-}
      if ! group_receipt_mode && [[ ${OMA_WRITER_SPACING:-} == 1 && -n $verified_main && $verified_main == "$MAIN" &&
            $blob =~ ^[0-9a-f]{40}$ ]] &&
         IFS=$'\t' read -r pr head file change pid title src < "$Q/req/$r" &&
         [[ $r == *."$pr"."$pid".pool-* && $head =~ ^[0-9a-f]{40}$ && $src == - &&
            $change == new && $file == proofs/*.lean ]] &&
         entry=$($G --no-lazy-fetch ls-tree "$head" -- "$file" 2>/dev/null) &&
         [[ $entry == "100644 blob $blob"$'\t'"$file" ]] &&
         $G --no-lazy-fetch cat-file -e "$blob^{blob}" 2>/dev/null; then
        (( ++pooled_count ))
      else
        retry+=("$r")
        continue
      fi
    fi
    eligible+=("$r")
  done
  if (( ${#retry[@]} )); then finish_group DEFER "${retry[@]}"; fi
  REQS=("${eligible[@]}")
}

# The existing push timer includes the last main probe, packing, transfer and
# recovery. Measure Git's own boundaries without changing negotiation or the
# pacing clock. Only emit known numeric fields. send-pack may be a nested
# process (HTTPS), and waiting for status can include the upload itself.
writer_transport_group() (
  local trace rc=0
  if (( ! ordinary_turn || complete_objects || ${#REQS[@]} < 4 )) ||
      [[ -n ${GIT_TRACE2_PERF+x} || -n ${GIT_TRACE2_PERF_BRIEF+x} ||
         ! -d /dev/fd || -e /dev/fd/3 || -e /dev/fd/4 ]] ||
      ! trace=$(mktemp "$PWD/gm-perf.XXXXXXXX" 2>/dev/null); then
    writer_transport "$@" 2>&1
    return
  fi
  # Trace2 can contain private arguments. Unlink the empty file first, with
  # separate read and append offsets. No named trace, pipe or helper holding
  # the writer lock survives this subshell. A setup failure skips tracing.
  if ! { exec 3>>"$trace" 4<"$trace"; } 2>/dev/null || ! rm -- "$trace" 2>/dev/null; then
    exec 3>&- 4<&-
    rm -f -- "$trace" 2>/dev/null || :
    writer_transport "$@" 2>&1
    return
  fi
  GIT_TRACE2_PERF=3 GIT_TRACE2_PERF_BRIEF=1 writer_transport "$@" 4<&- 2>&1 || rc=$?
  # "open" means the trace ended inside a phase (e.g. timeout). "-" means
  # unavailable. A missing or unfamiliar trace never changes a retry decision.
  local metrics
  metrics=$(LC_ALL=C awk -F '[[:space:]]*[|][[:space:]]*' -v rc="$rc" -v n="${#REQS[@]}" '
    NF != 8 || $1 !~ /^d[0-9]+$/ || $2 != "main" { next }
    $3 == "data" && $7 ~ /^negotiate_us(ing_fetch)?$/ && $8 ~ /^[.]*total_rounds:[0-9]+$/ {
      sub(/^.*:/, "", $8)
      if (length($8) <= 4) rounds = $8 + 0
    }
    $3 ~ /^region_(enter|leave)$/ && $8 ~ /^[.]*label:/ {
        sub(/^[.]*label:/, "", $8)
        if (($1 == "d0" && $7 == "push" && $8 == "transport_push") ||
            ($1 == "d0" && $7 ~ /^transport_pu(sh)?$/ && $8 == "get_refs_list") ||
            ($7 == "send_pack" && $8 ~ /^(push_negotiate|pack_objects|receive_status)$/)) {
          if ($3 == "region_enter") {
            if ($8 in ms) ambiguous = 1
            ms[$8] = "open"
          } else if (ms[$8] == "open" && $6 ~ /^[0-9]+[.][0-9]+$/ && $6 <= 3600) {
            ms[$8] = int(1000 * $6 + 0.5)
          } else ambiguous = 1
        }
      }
    function value(k) { return k in ms ? ms[k] : "-" }
    END {
      if (!ambiguous && ("transport_push" in ms || "push_negotiate" in ms))
        printf "group push stages: requests=%d rc=%d git-ms=%s refs-ms=%s negotiate-ms=%s pack-ms=%s status-ms=%s rounds=%s\n",
          n, rc, value("transport_push"), value("get_refs_list"), value("push_negotiate"),
          value("pack_objects"), value("receive_status"), (rounds == "" ? "-" : rounds)
    }' <&4 2>/dev/null) || metrics=""
  if [[ -n $metrics ]]; then
    echo "$metrics" >&2
    if [[ -n ${GITHUB_WORKSPACE:-} && -f $GITHUB_WORKSPACE/merger_out.txt && ! -L $GITHUB_WORKSPACE/merger_out.txt ]]; then
      printf '%s %s\n' "$(date -u +%H:%M:%S)" "$metrics" >> "$GITHUB_WORKSPACE/merger_out.txt" || :
    fi
  fi
  return "$rc"
)

# The leader, holding the main lock: every live request in the spool (oldest first, at most MAXCHAIN) in one push.
lead() {
  local pooled_count=0 TRY REQS R P H F M PID B64 SRC MAIN TIP C TREE CHANGES RES OUT HEADS INDEX_TIP BUILDER N=0 IDX="$PWD/gm_index_lead"
  local stage="$PWD/gm-filtered.git" transfer_note="" complete_objects=0 individual kept reason push_refused
  local handoff_request gap last wait_s refs_retries=0 push_started=0 push_clean=0
  local refreshed=0 recheck=0 race_retries=0 observed last_observed_main shared_rc reused=0 ordinary_turn=0 early_turn=0 prior_wait
  local paced=${shared_paced:-0} verified_main mode minimum prefix_tried=0
  local -a group_refs alt_prs
  local leader_slot="${PWD##*/work_}" publish_status
  [[ $leader_slot =~ ^[1-9][0-9]*$ ]] || leader_slot=unknown
  BUILDER=unprepared
  local -a push_context=() push_env=()
  find "$Q/res" -type f -mmin +30 -delete 2>/dev/null   # results nobody came back for
  find "$Q/req" -maxdepth 1 -name '.*' -type f -mmin +30 -delete 2>/dev/null
  for (( TRY=1; TRY<=10; TRY++ )); do
    read_group prune
    [ "${#REQS[@]}" -gt 0 ] || return 0
    if [[ ${OMA_WRITER_SPACING:-} == 1 ]]; then
      if [[ -e $GITHUB_WORKSPACE/writer-block-main ]]; then
        finish_group DEFER
        return 0
      fi
      # The dedicated publisher may build while the clock runs. Never sleep
      # across that clock with the sole writer lock held.
      ordinary_turn=1
      # The early turn (previous push start + gap) is for a full wave only. 12 Dec 05:11-06:15Z: 4 of 11 pushes
      # took it with 3-24 requests while the slots that the previous push freed were still refilling (full waves
      # averaged 46), stranding PRs ready 15-90 s later for a whole cycle. A smaller group waits for the plain turn
      # (previous push end + gap), at most one push duration later. MERGER_EARLY_MIN_GROUP=1 restores the old rule.
      if (( handoff_request )) || group_receipt_mode; then ordinary_turn=0; fi
      # Early turn for a full wave only (shared_turn_ready); a rebuild after a refused push keeps the turn it had
      # (writer_clock_restore gave its window back).
      early_turn=$ordinary_turn
      (( race_retries || ${#REQS[@]} >= ${MERGER_EARLY_MIN_GROUP:-36} )) || early_turn=0
      OMA_ORDINARY_GROUP_TURN=$early_turn writer_pacing_ready || return 0
      # Every admitted ordinary group has its heads confirmed live before the push, whichever worker leads it
      # and whether or not its prefetch survived a deferred turn (a cached head could be a superseded one).
      (( handoff_request )) || paced=1
      if (( ! handoff_request )); then
        for R in "${REQS[@]}"; do
          [[ ! -e $Q/req/.rq.$R ]] || { paced=1; recheck=1; break; }
        done
      fi
    else
      # Push spacing (29 Nov): ~3,200 merge commits in two hours swamped GitHub's event pipeline for this repository
      # (no push-triggered workflow ran, dispatches answered 502). At most one group push every PUSH_GAP seconds; the
      # requests that arrive meanwhile join the same chain. base/.github/merger-push-gap overrides it (0 disables).
      gap=$(tr -cd '0-9' < base/.github/merger-push-gap 2>/dev/null); gap=${gap:-${OMA_PUSH_GAP:-60}}
      last=$(cat /tmp/oma-last-group-push 2>/dev/null | tr -cd '0-9'); last=${last:-0}
      if (( handoff_request && gap < 90 )); then gap=90; fi
      wait_s=$(( last + gap - $(date +%s) ))
      if (( wait_s > 0 )); then
        if (( ! handoff_request && ! paced && wait_s >= 5 )); then
          # Let the spool grow before using at most one fetch timeout of this gap.
          if (( wait_s > FETCH_TIMEOUT + 2 )); then
            sleep "$(( wait_s - FETCH_TIMEOUT - 2 ))"
            (( TRY-- )); continue
          fi
          if ! filtered_group_enabled; then
            paced=1
            prefetch_paced_batch "$(( last + gap ))" 2>/dev/null || :
          fi
        fi
        wait_s=$(( last + gap - $(date +%s) ))
        (( wait_s <= 0 )) || sleep "$wait_s"
        continue   # re-read the spool: the chain has grown while we waited
      fi
    fi
    # main and every head not here yet, in one fetch
    T0=$(date +%s.%N)
    push_context=(); push_env=(); transfer_note=""; reused=0; pooled_count=0
    if (( complete_objects || handoff_request || recheck || ${#alt_prs[@]} )) ||
        [[ ${REQS[*]} == *.pool-* ]] || ! try_filtered_group; then
      verified_main=""
      if (( (paced || ${#alt_prs[@]}) && ! handoff_request )); then
        if ! confirm_paced_refs; then
          if [[ ${OMA_WRITER_SPACING:-} == 1 ]]; then retry_shared_group live-refs-unavailable
          else finish_group DEFER; fi
          return 0
        fi
        (( ${#REQS[@]} )) || return 0
        verified_main=$MAIN
      fi
      fetch_group "$verified_main" || { sleep 5; continue; }
      if [[ ${REQS[*]} == *.pool-* ]]; then
        verify_pooled_additions || { finish_group DEFER; return 0; }
        (( ${#REQS[@]} )) || return 0
      fi
      TIP=$MAIN; T1=$(date +%s.%N); BUILDER=index
      if (( paced && ! handoff_request && ! complete_objects )) && use_paced_prefix; then BUILDER=group
      elif try_group_build 4; then BUILDER=group
      else TIP=$MAIN; build_group; fi
      if (( complete_objects )); then transfer_note=" pack-retry"; fi
    fi
    if (( ${#alt_prs[@]} )); then
      recheck_alternate_heads || continue
      transfer_note+=" alt=${#alt_prs[@]}"
    fi
    T2=$(date +%s.%N)
    reason=unbuilt-request; push_refused=0
    # An incomplete mixed group is retried as a whole. In particular a RULE
    # decision must also describe a currently eligible head against live main.
    if (( handoff_request )) && [[ $TIP == "$MAIN" ]] &&
       ! guard_handoff_group; then
      echo "durable group eligibility was not confirmed" >&2
      finish_group DEFER
      return 0
    fi
    if [ "$TIP" != "$MAIN" ]; then
      # The spacing clock counts from the start of the push (4 Dec), but only for a plain push that succeeded by itself
      # (push_clean): a recovered, refs-confirmed or journaled publication keeps the clock at its end, as before.
      push_started=0; push_clean=0
      # push.negotiate: find what GitHub already has through the fetch protocol, which sees refs/pull/*, so the heads'
      # trees and blobs (already on GitHub) are not sent again; without it a chain of ten merges uploaded ten trees
      publish_status=0
      if (( handoff_request )) || { [[ $BUILDER == index || $BUILDER == group ]] && group_receipt_mode &&
          [[ ! -e "${GITHUB_WORKSPACE:-}/base/.github/merger-writer-handoff" ]]; }; then
        if { (( handoff_request )) && [[ $BUILDER != index && $BUILDER != group ]]; } ||
            ! publish_group_receipt "$handoff_request"; then
          # Retain each original attempt. A later worker may retry after the
          # review and recovery paths have refreshed their state.
          echo "durable group publication not confirmed" >&2
          finish_group DEFER
          return 0
        fi
      elif [[ ${OMA_WRITER_SPACING:-} == 1 ]]; then
        # A site or batch push can advance main while the ordinary group is
        # built. Re-read the pinned heads and rebuild once before consuming
        # a shared window on a chain GitHub would already have to refuse.
        if (( ! refreshed && TRY < 10 && ${#REQS[@]} > 1 )) && observed=$(shared_group_main) && [[ $observed != "$MAIN" ]]; then
          refreshed=1; paced=1; recheck=1
          continue
        fi
        # Measure how much earlier this successful push began than the old
        # end-based clock allowed. This is a turn measurement, not PR latency.
        prior_wait=$(writer_gap_remaining "$(date +%s)") || prior_wait=0
        (( prior_wait > 0 )) || prior_wait=0
        # Serialize delta selection only for complete ordinary chains.
        # Requests can outnumber actual commits when a group partly succeeds.
        # Leave small workers and explicit Git packing settings alone.
        local -a pack_opts=()
        local pack_cpus=""
        if (( ordinary_turn && ${#REQS[@]} >= 11 && ! complete_objects )) &&
           pack_cpus=$(nproc 2>/dev/null) && [[ $pack_cpus =~ ^[1-9][0-9]{0,3}$ ]] &&
           (( pack_cpus >= 4 )) &&
           $G "${push_context[@]}" rev-parse --git-dir >/dev/null 2>&1 &&
           awk -F '\t' -v count="${#REQS[@]}" -v tip="$TIP" '
             NF != 3 || !$1 || seen[$1]++ || $2 != "OK" || length($3) != 40 || $3 ~ /[^0-9a-f]/ || $3 ~ /^0+$/ || oids[$3]++ { bad=1 }
             { last=$3 }
             END { exit (bad || NR != count || last != tip) }
           ' gm_results 2>/dev/null; then
          if $G "${push_context[@]}" config --get-regexp '^pack\.(threads|window|windowmemory|depth|compression)$' >/dev/null 2>&1; then
            :
          elif [[ $? == 1 ]]; then
            if (( ${#REQS[@]} >= 36 )); then
              pack_opts=(-c pack.threads=1 -c pack.window=1)
            else
              pack_opts=(-c pack.threads=1 -c pack.window=2)
            fi
          fi
        fi
        if OUT=$(OMA_ORDINARY_GROUP_TURN=1 writer_transport_group timeout -k 5 "$PUSH_TIMEOUT" env LC_ALL=C "${push_env[@]}" $G "${push_context[@]}" "${pack_opts[@]}" -c push.negotiate=true push -q origin "$TIP:refs/heads/main"); then
          transfer_note+=" ordinary-early=${prior_wait}s"
          push_clean=1
        else
          shared_rc=$?
          # GitHub refused at the ref update because another writer moved main
          # (tools/merger_spacing.sh push_refused_lock_race): main did not move
          # for this push, as with git's own refusal. It fell to DEFER below
          # (whole group, >= 280 s lockout) until 12 Dec.
          ! declare -F push_refused_lock_race >/dev/null || ! push_refused_lock_race "$OUT" || shared_rc=race
          case "$shared_rc:$OUT" in
            *"[rejected]"*"(non-fast-forward)"*|*"[rejected]"*"(fetch first)"*|race:*)
              # Main moved under the push, nothing of ours landed: give the
              # window back and rebuild on the new main now, instead of a >= 280 s
              # lockout that expires the older members (DEFER). Bounded; then
              # the usual requeue.
              if (( race_retries < ${MERGER_RACE_RETRIES:-3} && TRY < 10 )) && writer_clock_restore; then
                race_retries=$((race_retries + 1)); refreshed=1; paced=1; recheck=1
                log_race_retry "$race_retries"
                continue
              fi
              retry_shared_group main-moved
              return 0 ;;
            *"HTTP 4"[0-9][0-9]*|*"error: 4"[0-9][0-9]*|*"gitmon"*|*"protected branch"*|*"repository rule"*|*"[remote rejected]"*"hook declined"*)
              # 13 Dec: name GitHub's throttling here, on stderr (git_merge.log; stdout is the caller's result), only
              # in the lead's log, so the dispatcher's back-off counts one push once
              [[ $OUT =~ (HTTP|error:)\ ?429|gitmon ]] && echo "group push throttled by GitHub (HTTP 429)" >&2
              finish_group DEFER; return 0 ;;
            124:*|137:*|*"$REFS_FAIL"*|*"RPC failed"*|*"hung up"*|*"disconnect"*|*"timed out"*|*"HTTP 50"[0-9]*)
              if shared_push_landed; then
                transfer_note=" shared-refs-confirmed"
              elif [[ $last_observed_main == "$MAIN" ]]; then
                retry_shared_group transport-base-confirmed
                return 0
              else
                finish_group DEFER
                return 0
              fi ;;
            *) finish_group DEFER; return 0 ;;
          esac
        fi
      else
        push_started=$(date +%s)
        if OUT=$(timeout -k 5 "$PUSH_TIMEOUT" env "${push_env[@]}" $G "${push_context[@]}" -c push.negotiate=true push -q origin "$TIP:refs/heads/main" 2>&1); then
          push_clean=1
        else
          PRC=$?; [[ $PRC == 124 || $PRC == 137 ]] && OUT+=" (push timed out after ${PUSH_TIMEOUT} s)"
          recover_group_transport ||
            { [[ $OUT == *"$REFS_FAIL"* || $OUT == *"timed out"* || $OUT == *"RPC failed"* || $OUT == *"hung up unexpectedly"* ]] &&
              refs_landed "$TIP" && transfer_note=" refs-confirmed"; } || publish_status=1
        fi
      fi
      if (( publish_status == 0 )); then
        if (( push_clean )); then
          # Shared transport has already recorded both ends under the main lock.
          [[ ${OMA_WRITER_SPACING:-} == 1 ]] || echo "$push_started" > /tmp/oma-last-group-push
        elif [[ $transfer_note != " shared-refs-confirmed" ]]; then
          date +%s > /tmp/oma-last-group-push
        fi
        (( ! refreshed )) || transfer_note+=" refreshed-main"
        N=$(grep -c $'\tOK\t' gm_results)
        (( ! pooled_count )) || transfer_note+=" pooled=$pooled_count"
        echo "group commit: $N merges in one push ($TIP) fetch=$(echo "$T1 - $T0" | bc)s build=$(echo "$T2 - $T1" | bc)s push=$(echo "$(date +%s.%N) - $T2" | bc)s builder=$BUILDER$transfer_note prebuilt=$reused slot=$leader_slot requests=${#REQS[@]}" >&2
      elif [[ ( $BUILDER == filtered || $BUILDER == slots ) && $OUT == *"from promisor remote"* && $OUT == *"unpack failed"* ]]; then
        # The receiver rejected this incomplete pack. Re-read main and rebuild
        # with the ordinary checkout before returning individual receipts.
        complete_objects=1
        echo "filtered transfer: incomplete pack refused, retrying the group" >&2
        continue
      elif [[ $OUT == *"$REFS_FAIL"* ]] && (( refs_retries < 3 )); then
        # GitHub's ref update failed and main is not our chain: the whole chain again on the live main, after a pause.
        refs_retries=$((refs_retries + 1))
        echo "group push: GitHub ref update failed (try $refs_retries), retrying the group" >&2
        sleep 10; continue
      elif printf '%s' "$OUT" | grep -qiE "$RACE"; then
        sleep 1; continue   # main moved (a push from elsewhere): the whole chain again on the new main
      else
        case "$OUT" in
          *"shallow update not allowed"*) reason=shallow-update ;;
          *"unpack failed"*|*"missing necessary objects"*) reason=incomplete-pack ;;
          *"error: 403"*|*"HTTP 403"*|*"protected branch"*|*"repository rule"*) reason=policy-refusal ;;
          *"timed out"*|*"RPC failed"*|*"hung up unexpectedly"*) reason=transport ;;
          *) reason=other-refusal ;;
        esac
        echo "group push refused: ${OUT:0:200}" >&2
        push_refused=1
        # A transport refusal whose chain is not on main (checked just above): the next paced group, all or nothing.
        if [[ $reason == transport ]] && (( ! handoff_request )) && [[ ${OMA_WRITER_SPACING:-} != 1 ]] && group_can_wait; then
          push_refused=2; date +%s > /tmp/oma-last-group-push
        fi
      fi
    fi
    individual=0; kept=0
    while IFS=$'\t' read -r R S X; do
      if (( push_refused == 2 )) && [[ $S == OK ]]; then : > "$Q/req/.rq.$R"; kept=$((kept + 1)); continue; fi
      if (( push_refused )) && [[ $S == OK ]]; then S=ALONE; X=-; fi
      # Writer spacing: a request this leader could not build (its head not read in time, git_merge.sh build_group) is
      # kept for the next paced group, once (.rq) and only while it can still wait (alone_can_wait), instead of going
      # alone: merge_alone right after this group's push only meets the writer cooldown (exit 3), and the review is then
      # done again from the start. 11 Dec 00:13: a 170 s fetch, "4 merges ... requests=49", 45 x "writer cooldown".
      # MERGER_ALONE_REQUEUE=0: as before.
      # (only after a push that published this group, TIP != MAIN: with nothing published, an older request may go
      # alone meanwhile and start another gap)
      if (( ! push_refused && ! handoff_request )) && [[ $S == ALONE && $TIP != "$MAIN" && ${OMA_WRITER_SPACING:-} == 1 &&
          ${MERGER_ALONE_REQUEUE:-1} != 0 ]] && alone_can_wait "$R" && : > "$Q/req/.rq.$R"; then
        kept=$((kept + 1)); continue
      fi
      [[ $S != ALONE ]] || individual=$((individual + 1))
      if [[ $S == OK && $transfer_note == *journal* ]]; then S=JOURNALED; fi
      printf '%s\t%s\n' "$S" "$X" > "$Q/res/.$R"; mv "$Q/res/.$R" "$Q/res/$R"; rm -f "$Q/req/$R"
    done < gm_results
    (( individual == 0 )) || log_individual_fallback "$individual" "$reason"
    (( kept == 0 )) || log_group_requeue "$kept" "$reason"
    return 0
  done
  if (( handoff_request )); then
    finish_group DEFER
  else
    log_individual_fallback "${#REQS[@]}" attempts-exhausted
    finish_group ALONE
  fi
}

finish_group() {
  local status=$1 request
  shift
  (( $# )) || set -- "${REQS[@]}"
  for request in "$@"; do
    printf '%s\t-\n' "$status" > "$Q/res/.$request" && mv "$Q/res/.$request" "$Q/res/$request"
    rm -f "$Q/req/$request"
  done
}

# Wait for the main lock in short slices and look for this request's result between them. The leader writes each
# result atomically (mv), so it can be read without the lock. Before, a slot whose merge had just landed still waited
# for the lock to read its result, and a new leader that took the lock first held it through the whole next push gap
# (1 Dec: at 300 s that came within ~90 s of the 900 s worker limit; landed merges then timed out and were redone).
# 0: lock held; 1: result ready without the lock; 2: no lock and no result after 1200 s (the worker's limit).
wait_request_lock() {
  local fd=$1 waited=0
  until flock -w 5 "$fd"; do
    [ -f "$Q/res/$RID" ] && return 1
    waited=$(( waited + 5 ))
    (( waited < 1200 )) || return 2
  done
  return 0
}
wait_main_lock() {
  if [[ ${OMA_WRITER_SPACING:-} == 1 ]]; then
    wait_request_lock 7 || return $?
    prefetch_shared_turn
    [[ ! -f $Q/res/$RID ]] || return 1
  fi
  wait_request_lock 8
}
shared_paced=0
if [[ ${OMA_WRITER_SPACING:-} == 1 ]]; then
  exec 7>> "$Q/ordinary-leader.lock" || fail "cannot open ordinary leader lock" 3
fi
for (( ROUND=1; ROUND<=12; ROUND++ )); do
  wait_main_lock; GOT=$?
  if (( GOT == 2 )); then
    [[ $RID != *.handoff ]] || fail "handed-off review is still waiting for the writer" 3
    rm -f "$Q/req/$RID"; fail "main locked"
  fi
  LOCKED=0
  if (( GOT == 0 )); then LOCKED=1; [ -f "$Q/res/$RID" ] || lead; fi
  if [[ ${OMA_WRITER_SPACING:-} == 1 ]]; then flock -u 7; fi
  if [ -f "$Q/res/$RID" ]; then
    IFS=$'\t' read -r S X < "$Q/res/$RID"
    # Handed back alone: say so before the result disappears, so no leader starts a requeue gap meanwhile.
    case "$S" in OK|JOURNALED|RULE|DEFER|FAIL) ;; *) : > "$Q/res/.alone.$RID" ;; esac
    rm -f "$Q/res/$RID"
    (( LOCKED )) && flock -u 8
    if [[ $RID == *.handoff ]]; then
      case "$S" in JOURNALED|RULE) ;; *) fail "handed-off review needs the ordinary retry queue" 3 ;; esac
    fi
    case "$S" in
      OK) echo "$X"; exit 0 ;;
      JOURNALED) : > writer-receipt.flag; echo "$X"; exit 0 ;;
      RULE) fail "$X" 2 ;;
      DEFER) fail "durable group publication not confirmed" 3 ;;
      FAIL) fail "$X" ;;
      *) (( ! alternate_head )) || fail "alternate head needs a freshly confirmed group" 3; merge_alone ;;
    esac
  fi
  (( LOCKED )) && flock -u 8
  if [[ ${OMA_WRITER_SPACING:-} == 1 ]]; then
    # The outer verdict timeout bounds a wait. Keep the registered request
    # while another publisher owns this window, without occupying its lock.
    if ! writer_pacing_ready; then ROUND=0; sleep 2; fi
  fi
done
if [[ $RID == *.handoff ]]; then
  fail "handed-off review is still waiting for the writer" 3
fi
(( ! alternate_head )) || fail "alternate head needs a freshly confirmed group" 3
rm -f "$Q/req/$RID"; : > "$Q/res/.alone.$RID"; merge_alone
