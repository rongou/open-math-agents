#!/usr/bin/env bash
# GitHub's "[remote rejected] main (fatal error in commit_refs)" (30 Nov, ~22:55 onwards) must not break a group into
# one-by-one merges, nor turn a merge into a single-parent commit: tools/git_merge.sh confirms main against the commit
# it sent and otherwise retries the same request on the live main.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fixture=$(mktemp -d)
Q=/tmp/oma-merge-spool
cleanup() { rm -rf "$fixture" "$Q"; }
trap cleanup EXIT
[[ -z ${KEEP:-} ]] || trap - EXIT
rm -rf "$Q"
real_git=$(command -v git)
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
unset GITHUB_WORKSPACE OMA_WRITER_SPACING OMA_MERGE_ALONE || :
sleep() { :; }; export -f sleep

# A git that answers the first push to main like GitHub's failed ref transaction. FAIL_MODE=lost: nothing is updated;
# FAIL_MODE=landed: the update happens but the answer is the same error.
mkdir -p "$fixture/bin"
cat > "$fixture/bin/git" <<EOF
#!/usr/bin/env bash
if [[ " \$* " == *' ls-remote --refs --heads origin refs/heads/main ' && \$* == *refs/heads/main ]]; then
  if [[ \${FAIL_MODE:-} == unobservable && -e "$fixture/failed-once" ]]; then exit 1; fi
  if [[ \${FAIL_MODE:-} == before-push && ! -e "$fixture/advanced" ]]; then
    "$real_git" --git-dir="$fixture/origin.git" update-ref refs/heads/main refs/heads/race || exit 1
    touch "$fixture/advanced"
  elif [[ \${FAIL_MODE:-} == delayed && -e "$fixture/failed-once" && ! -e "$fixture/stale-read" ]]; then
    touch "$fixture/stale-read"
    printf '%s\trefs/heads/main\n' "\$("$real_git" -C "$fixture/seed" rev-parse main)"
    exit 0
  fi
fi
if [[ -e "$fixture/hide13" && " \$* " == *" rev-parse "*":proofs/p13.lean "* ]]; then exit 128; fi
for a in "\$@"; do
  if [[ \$a == push ]]; then echo push >> "$fixture/attempts"; fi
  if [[ \$a == push && ( ! -e "$fixture/failed-once" || \${FAIL_MODE:-} == lost-twice ) ]]; then
    touch "$fixture/failed-once"
    case "\${FAIL_MODE:-lost}" in
      before-push) exec "$real_git" "\$@" ;;
      forbidden) echo "RPC failed; HTTP 403" >&2; exit 1 ;;
      during-push)
        "$real_git" --git-dir="$fixture/origin.git" update-ref refs/heads/main refs/heads/race || exit 1
        exec "$real_git" "\$@" ;;
      landed|delayed) "$real_git" "\$@" >/dev/null 2>&1 || exit 1 ;;
    esac
    echo "To file://$fixture/origin.git" >&2
    echo " ! [remote rejected]     0000000 -> main (fatal error in commit_refs)" >&2
    echo "error: failed to push some refs to 'file://$fixture/origin.git'" >&2
    exit 1
  fi
done
exec "$real_git" "\$@"
EOF
chmod +x "$fixture/bin/git"

setup() {
  rm -rf "$fixture"/origin.git "$fixture"/seed "$fixture"/work_* "$fixture/failed-once" "$fixture/attempts" "$fixture/advanced" "$fixture/stale-read" "$Q"
  git init -q --bare -b main "$fixture/origin.git"
  git init -q -b main "$fixture/seed"
  mkdir -p "$fixture/seed/tools" "$fixture/seed/.github" "$fixture/seed/proofs"
  cp "$here/tools/merger_spacing.sh" "$fixture/seed/tools/"
  printf '0\n' > "$fixture/seed/.github/merger-push-gap"
  echo base > "$fixture/seed/proofs/base.lean"
  git -C "$fixture/seed" add -A && git -C "$fixture/seed" commit -qm base
  git -C "$fixture/seed" push -q "file://$fixture/origin.git" main
  local pr
  for pr in 11 12; do
    git -C "$fixture/seed" checkout -q -b "pr$pr" main
    echo "theorem t$pr : True := trivial" > "$fixture/seed/proofs/p$pr.lean"
    git -C "$fixture/seed" add -A && git -C "$fixture/seed" commit -qm "p$pr"
    git -C "$fixture/seed" push -q "file://$fixture/origin.git" "HEAD:refs/pull/$pr/head"
    git -C "$fixture/seed" checkout -q main
  done
  for slot in 1 2; do
    mkdir -p "$fixture/work_$slot"
    git clone -q "file://$fixture/origin.git" "$fixture/work_$slot/base"
  done
}

merge() {  # slot pr [env...]
  local slot=$1 pr=$2; shift 2
  local head
  head=$(git -C "$fixture/seed" rev-parse "pr$pr")
  ( cd "$fixture/work_$slot" && env PATH="$fixture/bin:$PATH" REPO=o/r PR=$pr HEAD_SHA=$head FPATH=proofs/p$pr.lean \
      MODE=new TITLE="p$pr" "$@" bash "$here/tools/git_merge.sh" 2> "$fixture/work_$slot/gm.log" )
}

main_has() { git --git-dir="$fixture/origin.git" cat-file -e "main:$1" 2>/dev/null; }
two_parents() { [[ $(git --git-dir="$fixture/origin.git" rev-list --parents -n1 "$1" | wc -w) == 3 ]]; }

# 1. A group whose first push is refused by the failed ref update is retried as a group, not handed back.
setup
exec 8> /tmp/oma-git-merge-main.lock
flock 8
merge 1 11 & a=$!
merge 2 12 & b=$!
for _ in $(seq 100); do [[ $(ls "$Q/req" 2>/dev/null | grep -vc '^\.') == 2 ]] && break; command sleep 0.1; done
flock -u 8
wait "$a"; wait "$b"
main_has proofs/p11.lean && main_has proofs/p12.lean
cat "$fixture"/work_*/gm.log | grep -q 'group commit: 2 merges in one push'
cat "$fixture"/work_*/gm.log | grep -q 'GitHub ref update failed (try 1)'
! cat "$fixture"/work_*/gm.log | grep -q 'group push refused'
two_parents main && two_parents main~1

# 2. The update landed although the answer was the error: confirmed, not pushed again, not handed back.
setup
FAIL_MODE=landed
export FAIL_MODE
flock 8
merge 1 11 & a=$!
merge 2 12 & b=$!
for _ in $(seq 100); do [[ $(ls "$Q/req" 2>/dev/null | grep -vc '^\.') == 2 ]] && break; command sleep 0.1; done
flock -u 8
wait "$a"; wait "$b"
main_has proofs/p11.lean && main_has proofs/p12.lean
cat "$fixture"/work_*/gm.log | grep -q 'group commit: 2 merges in one push.*refs-confirmed'
! cat "$fixture"/work_*/gm.log | grep -q 'retrying'
[[ $(git --git-dir="$fixture/origin.git" rev-list --first-parent --count main) == 3 ]]
unset FAIL_MODE

# 3. One-by-one merge: retried as a two-parent merge, never the single-parent fallback that closes the pull request.
setup
merge 1 11 OMA_MERGE_ALONE=1
main_has proofs/p11.lean
two_parents main
grep -q 'GitHub ref update failed, retrying' "$fixture/work_1/gm.log"
! grep -q 'two-parent push refused' "$fixture/work_1/gm.log"
echo "test_git_merge_commit_refs: ok"

# Shared ordinary groups still own the original checked rows. Use the real
# shared clock and open the next window explicitly in the refusal fixture.
export OMA_WRITER_SPACING=1 GITHUB_WORKSPACE=$fixture OMA_WRITER_CLOCK="$fixture/shared-clock"
ln -s "$fixture/seed" "$fixture/base"
touch "$fixture/merger_out.txt"
start_shared_group() {
  setup
  cp "$here/tools/verify_writer_head.py" "$fixture/seed/tools/"
  git -C "$fixture/seed" checkout -qb race main
  echo outside > "$fixture/seed/outside"
  git -C "$fixture/seed" add outside && git -C "$fixture/seed" commit -qm outside
  git -C "$fixture/seed" push -q "file://$fixture/origin.git" race
  git -C "$fixture/seed" checkout -q main
  for slot in 1 2; do cp "$here/tools/verify_writer_head.py" "$fixture/work_$slot/base/tools/"; done
  printf '0\n' > "$OMA_WRITER_CLOCK"
  : > "$fixture/merger_out.txt"
  flock 8
  merge 1 11 > "$fixture/result11" & a=$!
  merge 2 12 > "$fixture/result12" & b=$!
  for _ in $(seq 100); do [[ $(ls "$Q/req" 2>/dev/null | grep -vc '^\.') == 2 ]] && break; command sleep 0.1; done
  [[ $(ls "$Q/req" | grep -vc '^\.') == 2 ]]
  if [[ ${1:-} == mark-11 ]]; then
    local request
    for request in "$Q"/req/*.11.*; do : > "$Q/req/.rq.${request##*/}"; done
  fi
  flock -u 8
}

export FAIL_MODE=delayed
start_shared_group
wait "$a"; wait "$b"
[[ -e $fixture/stale-read && $(wc -l < "$fixture/attempts") -eq 1 ]]
[[ $(cat "$fixture/result12") == "$(git --git-dir="$fixture/origin.git" rev-parse main)" ||
   $(cat "$fixture/result11") == "$(git --git-dir="$fixture/origin.git" rev-parse main)" ]]
grep -q 'shared-refs-confirmed' "$fixture"/work_*/gm.log
(( $(cat "$OMA_WRITER_CLOCK") > $(date +%s) + 80 ))

export FAIL_MODE=before-push
start_shared_group
wait "$a"; wait "$b"
[[ $(wc -l < "$fixture/attempts") -eq 1 ]]
main_has outside
main_has proofs/p11.lean
main_has proofs/p12.lean
grep -q 'refreshed-main' "$fixture"/work_*/gm.log

# git refuses the push itself when main moved underneath it: nothing was
# sent, so the leader gives the window back and rebuilds at once (9 Dec).
export FAIL_MODE=during-push
start_shared_group
wait "$a"; wait "$b"
[[ $(wc -l < "$fixture/attempts") -eq 2 ]]
main_has outside && main_has proofs/p11.lean && main_has proofs/p12.lean
two_parents main && two_parents main~1
grep -q 'writer race: main moved under the push, rebuilding at once (try 1).*requests=2' "$fixture/merger_out.txt"
! grep -q 'kept.*main-moved' "$fixture/merger_out.txt"
(( $(cat "$OMA_WRITER_CLOCK") <= $(date +%s) ))

# With immediate retries off, the refusal keeps the old paced requeue.
export MERGER_RACE_RETRIES=0
start_shared_group
for _ in $(seq 100); do compgen -G "$Q/req/.rq.*" >/dev/null && break; command sleep 0.1; done
[[ $(find "$Q/req" -name '.rq.*' | wc -l) -eq 2 && $(wc -l < "$fixture/attempts") -eq 1 ]]
if main_has proofs/p11.lean || main_has proofs/p12.lean; then exit 1; fi
# One contributor changed their head during the gap. Only the other checked
# head can land. Neither outcome may cause an individual push.
git --git-dir="$fixture/origin.git" update-ref refs/pull/11/head refs/heads/race
echo 0 > "$OMA_WRITER_CLOCK"
rc=0; wait "$a" || rc=$?; [[ $rc == 3 ]]
wait "$b"
if main_has proofs/p11.lean; then exit 1; fi
main_has proofs/p12.lean
main_has outside
two_parents main
[[ $(wc -l < "$fixture/attempts") -eq 2 ]]
grep -q '2/2 kept.*main-moved' "$fixture/merger_out.txt"
unset MERGER_RACE_RETRIES

wait_for_retry() {
  local expected=$1
  for _ in $(seq 100); do
    [[ $(find "$Q/req" -name '.rq.*' | wc -l) -ge $expected ]] && break
    command sleep 0.1
  done
  [[ $(find "$Q/req" -name '.rq.*' | wc -l) -ge $expected && $(wc -l < "$fixture/attempts") -eq 1 ]]
  (( $(cat "$OMA_WRITER_CLOCK") > $(date +%s) + 80 ))
}

# A failed push with the old base still visible costs one more paced turn,
# with no new worker reviews. Both original checked heads reach main once.
export FAIL_MODE=lost
start_shared_group
wait_for_retry 2
echo 0 > "$OMA_WRITER_CLOCK"
wait "$a"; wait "$b"
[[ $(wc -l < "$fixture/attempts") -eq 2 ]]
grep -q '2/2 kept.*transport-base-confirmed' "$fixture/merger_out.txt"
main_has proofs/p11.lean && main_has proofs/p12.lean
two_parents main && two_parents main~1
[[ $(git --git-dir="$fixture/origin.git" rev-list --first-parent --count main) == 3 ]]

# An exhausted review gets its own deferral; its peer still gets its turn.
start_shared_group mark-11
rc=0; wait "$a" || rc=$?; [[ $rc == 3 ]]
wait_for_retry 1
echo 0 > "$OMA_WRITER_CLOCK"
wait "$b"
main_has proofs/p12.lean
if main_has proofs/p11.lean; then exit 1; fi
grep -q '1/2 kept.*transport-base-confirmed' "$fixture/merger_out.txt"
[[ $(wc -l < "$fixture/attempts") -eq 2 ]]

# Writer spacing: a request the leader could not build (its head unread: build_group's ALONE, as when a slow fetch left
# 45 heads unread, 11 Dec 00:13) is kept once for the next paced group instead of going alone into the writer cooldown
# (exit 3, a full review again); it lands with that group. MERGER_ALONE_REQUEUE=0: alone at once, the cooldown, as before.
start_unbuilt_group() {
  setup
  rm -f "$fixture/hide13"
  cp "$here/tools/verify_writer_head.py" "$fixture/seed/tools/"
  git -C "$fixture/seed" checkout -qb pr13 main
  echo "theorem t13 : True := trivial" > "$fixture/seed/proofs/p13.lean"
  git -C "$fixture/seed" add -A && git -C "$fixture/seed" commit -qm p13
  git -C "$fixture/seed" push -q "file://$fixture/origin.git" "HEAD:refs/pull/13/head"
  git -C "$fixture/seed" checkout -q main
  for slot in 1 2; do cp "$here/tools/verify_writer_head.py" "$fixture/work_$slot/base/tools/"; done
  printf '0\n' > "$OMA_WRITER_CLOCK"
  : > "$fixture/merger_out.txt"
  flock 8
  merge 1 11 OMA_VERDICT_T0="$(date +%s)" "$@" > "$fixture/result11" & a=$!
  merge 2 13 OMA_VERDICT_T0="$(date +%s)" "$@" > "$fixture/result13" & b=$!
  for _ in $(seq 100); do [[ $(ls "$Q/req" 2>/dev/null | grep -vc '^\.') == 2 ]] && break; command sleep 0.1; done
  [[ $(ls "$Q/req" | grep -vc '^\.') == 2 ]]
  touch "$fixture/hide13"   # (both spooled: the leader now fails to read #13's file, as an unfetched head)
  flock -u 8
}
export FAIL_MODE=landed
start_unbuilt_group
for _ in $(seq 150); do compgen -G "$Q/req/.rq.*.13.*" >/dev/null && break; command sleep 0.1; done
compgen -G "$Q/req/.rq.*.13.*" >/dev/null
for _ in $(seq 150); do grep -q 'kept for the next paced group' "$fixture/merger_out.txt" && break; command sleep 0.1; done
grep -q '1/2 kept for the next paced group.*reason=unbuilt-request' "$fixture/merger_out.txt"
! grep -q 'writer fallback' "$fixture/merger_out.txt"
rm -f "$fixture/hide13"; echo 0 > "$OMA_WRITER_CLOCK"
wait "$a"; wait "$b"
main_has proofs/p11.lean && main_has proofs/p13.lean
two_parents main && two_parents main~1
! grep -q 'writer fallback' "$fixture/merger_out.txt"
start_unbuilt_group MERGER_ALONE_REQUEUE=0
rc=0; wait "$b" || rc=$?
wait "$a"
[[ $rc == 3 ]]
if main_has proofs/p13.lean; then exit 1; fi
main_has proofs/p11.lean
! compgen -G "$Q/req/.rq.*" >/dev/null
grep -q 'writer fallback: 1/2 individual' "$fixture/merger_out.txt"
! grep -q 'kept for the next paced group' "$fixture/merger_out.txt"
rm -f "$fixture/hide13"

# A second outage releases the original workers. A policy refusal or an
# unreadable remote after transport never authorizes a replay or a receipt.
for FAIL_MODE in lost-twice forbidden unobservable; do
  export FAIL_MODE
  start_shared_group
  expected=1
  if [[ $FAIL_MODE == lost-twice ]]; then
    wait_for_retry 2
    echo 0 > "$OMA_WRITER_CLOCK"
    expected=2
  fi
  for pid in "$a" "$b"; do rc=0; wait "$pid" || rc=$?; [[ $rc == 3 ]]; done
  [[ $(wc -l < "$fixture/attempts") -eq $expected && ! -s $fixture/result11 && ! -s $fixture/result12 ]]
  if main_has proofs/p11.lean || main_has proofs/p12.lean; then exit 1; fi
done
echo "test_git_merge_commit_refs: shared ordinary recovery ok"
