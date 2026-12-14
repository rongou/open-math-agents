#!/usr/bin/env bash
# Shared writer (OMA_WRITER_SPACING=1): when git refuses the group push because
# main moved underneath it ("[rejected] (fetch first)"), nothing was sent. The
# leader gives the spacing window back and rebuilds on the new main at once.
# Before 9 Dec the refused attempt kept the clock at now+100, a >= 280 s
# lockout with a 180 s gap, and older members were deferred (request_can_wait).
# The same with GitHub's refusal at the ref update ("[remote rejected] main ->
# main (cannot lock ref 'refs/heads/main': is at X but expected Y)"): until
# 12 Dec it deferred the whole group (RACE_KIND=lock).
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
if [[ -z ${RACE_KIND:-} ]]; then
  RACE_KIND=fetch bash "$0" && RACE_KIND=lock bash "$0"; exit
fi
fixture=$(mktemp -d)
Q=/tmp/oma-merge-spool
cleanup() { rm -rf "$fixture" "$Q"; }
trap cleanup EXIT
rm -rf "$Q"
real_git=$(command -v git)
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
unset OMA_MERGE_ALONE || :

# The first push to main races with another writer: main moves just before it.
mkdir -p "$fixture/bin"
cat > "$fixture/bin/git" <<EOF
#!/usr/bin/env bash
for a in "\$@"; do
  if [[ \$a == push && ! -e "$fixture/raced" ]]; then
    : > "$fixture/raced"
    "$real_git" -C "$fixture/other" push -q "file://$fixture/origin.git" HEAD:refs/heads/main
    if [[ $RACE_KIND == lock ]]; then
      echo "To https://github.com/o/r" >&2
      echo " ! [remote rejected] HEAD -> main (cannot lock ref 'refs/heads/main': is at 1111111111111111111111111111111111111111 but expected 2222222222222222222222222222222222222222)" >&2
      echo "error: failed to push some refs to 'https://github.com/o/r'" >&2
      exit 1
    fi
    break
  fi
done
exec "$real_git" "\$@"
EOF
chmod +x "$fixture/bin/git"

git init -q --bare -b main "$fixture/origin.git"
git init -q -b main "$fixture/seed"
mkdir -p "$fixture/seed/tools" "$fixture/seed/.github" "$fixture/seed/proofs"
cp "$here/tools/merger_spacing.sh" "$fixture/seed/tools/"
printf '180\n' > "$fixture/seed/.github/merger-push-gap"
echo base > "$fixture/seed/proofs/base.lean"
git -C "$fixture/seed" add -A && git -C "$fixture/seed" commit -qm base
git -C "$fixture/seed" push -q "file://$fixture/origin.git" main
git clone -q "file://$fixture/origin.git" "$fixture/other"
echo other > "$fixture/other/proofs/other.lean"
git -C "$fixture/other" add -A && git -C "$fixture/other" commit -qm "[site] other"
git -C "$fixture/seed" checkout -q -b pr11 main
echo "theorem t11 : True := trivial" > "$fixture/seed/proofs/p11.lean"
git -C "$fixture/seed" add -A && git -C "$fixture/seed" commit -qm p11
git -C "$fixture/seed" push -q "file://$fixture/origin.git" "HEAD:refs/pull/11/head"
mkdir -p "$fixture/work_1"
git clone -q "file://$fixture/origin.git" "$fixture/work_1/base"
: > "$fixture/work_1/merger_out.txt"
# The last group push ran 200-150 s ago: an ordinary turn may start 180 s
# after its start, but not yet 180 s after its end. The retry must keep that.
# (A one-request group takes that early turn only with MERGER_EARLY_MIN_GROUP=1.)
now=$(date +%s)
echo "$((now - 150))" > "$fixture/clock"; echo "$((now - 200)) $((now - 150))" > "$fixture/clock.ordinary"

head=$(git -C "$fixture/seed" rev-parse pr11)
start=$(date +%s)
( cd "$fixture/work_1" && env PATH="$fixture/bin:$PATH" GITHUB_WORKSPACE="$fixture/work_1" OMA_WRITER_SPACING=1 MERGER_EARLY_MIN_GROUP=1 \
    OMA_WRITER_CLOCK="$fixture/clock" REPO=o/r PR=11 HEAD_SHA=$head FPATH=proofs/p11.lean MODE=new TITLE=p11 \
    timeout 120 bash "$here/tools/git_merge.sh" > "$fixture/out" 2> "$fixture/gm.log" ) ||
  { echo "merge failed" >&2; cat "$fixture/gm.log" "$fixture/work_1/merger_out.txt" >&2; exit 1; }
took=$(( $(date +%s) - start ))
[[ -e $fixture/raced ]] || { echo "the race was not staged" >&2; exit 1; }
git --git-dir="$fixture/origin.git" cat-file -e main:proofs/p11.lean
git --git-dir="$fixture/origin.git" cat-file -e main:proofs/other.lean
grep -q 'writer race: main moved under the push, rebuilding at once (try 1)' "$fixture/work_1/merger_out.txt" ||
  { echo "no race retry logged" >&2; cat "$fixture/gm.log" "$fixture/work_1/merger_out.txt" >&2; exit 1; }
(( took < 15 )) || { echo "merge took ${took}s after a refused push" >&2; exit 1; }
# The landed push owns the clock again: the next group waits the full gap.
stamp=$(cat "$fixture/clock")
(( stamp >= start )) || { echo "clock $stamp not stamped by the landed push" >&2; exit 1; }
echo "test_git_merge_race_retry ($RACE_KIND): ok (${took}s)"
