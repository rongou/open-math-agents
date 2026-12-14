#!/usr/bin/env bash
# slot_clean (tools/verdict_one.sh): a review drops the objects, refs, index entries and shallow lines that the
# previous review in the same slot fetched, and leaves a repository that the next review can fetch into and read.
set -euo pipefail
cd "$(dirname "$0")/.."
src=$PWD
t=$(mktemp -d); trap 'rm -rf -- "$t"' EXIT
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t GIT_CONFIG_NOSYSTEM=1 HOME=$t
fail() { echo "FAIL: $*"; exit 1; }
[[ -d /proc/self ]] || { echo "SKIP test_verdict_slot_clean: needs /proc (slot_clean never cleans without it)"; exit 0; }
sed -n '/^slot_clean() {$/,/^}$/p' tools/verdict_one.sh > "$t/fn.sh"
[[ -s $t/fn.sh ]] || fail "slot_clean not found"
source "$t/fn.sh"

up=$t/up; git init -q -b main "$up"
commit() {  # $1: tag; adds proofs and statements, enough objects for a pack (> unpackLimit 100)
  mkdir -p "$up/statements" "$up/data" "$up/proofs" "$up/content/proposals"
  for i in $(seq 1 ${2:-120}); do echo "$1 $i $RANDOM" > "$up/proofs/p$1_$i.lean"; done
  echo "s $1" > "$up/statements/s$1.lean"; echo "{\"c\":\"$1\"}" > "$up/data/catalog.json"
  echo "p $1" > "$up/content/proposals/x.md"
  git -C "$up" add -A && git -C "$up" commit -qm "c$1"
}
commit 1; commit 2; commit 3
git clone -q --depth 2 --no-local "file://$up" "$t/base"
git -C "$t/base" config core.logAllRefUpdates true
git -C "$t/base" config gc.auto 0
cp -a "$t/base" "$t/base_1"
mkdir "$t/work_1"; ln -s "$t/base_1" "$t/work_1/base"
cd "$t/work_1"
gd=$t/base_1/.git
count() { ( cd "$gd/objects" && { find pack -name 'pack-*.pack'; find . -mindepth 2 -maxdepth 2 -type f -path './[0-9a-f][0-9a-f]/*'; } | wc -l ); }

review() {  # what one review (and a group it leads, git_merge.sh) fetches and writes into the slot
  git -C base fetch -q --atomic --no-tags --no-write-fetch-head --refmap= --depth 2 origin \
    "+refs/heads/main:refs/oma/review/head" "+refs/heads/main:refs/oma/review/main"
  git -C "$up" checkout -q -B pr main && echo "pr $RANDOM" > "$up/proofs/pr.lean" && git -C "$up" add -A &&
    git -C "$up" commit -qm pr && git -C "$up" checkout -q main
  git -C base -c fetch.unpackLimit=100000 fetch -q --depth 3 origin pr   # a few objects: unpacked loose
  git -C base fetch -q --depth 2 origin main   # moves refs/remotes/origin/main (and its reflog)
  lint_main=$(git -C base rev-parse --verify 'FETCH_HEAD^{commit}')
  git -C base checkout -q "$lint_main" -- statements data
  git -C base checkout -q "$lint_main" -- content/proposals
  local c; c=$(git -C base commit-tree -p "$lint_main" -m group "$lint_main^{tree}")
  git -C base update-ref refs/oma/req/1 "$lint_main"; git -C base update-ref refs/oma/main "$lint_main"
  git -C base update-ref refs/oma/paced/0 "$c"; git -C base update-ref "refs/oma/group-$RANDOM" "$c"
}

# 1: the first review records the slot as copied, removes nothing
before=$(count); out=$(slot_clean)
[[ -z $out && -s $gd/oma-slot-objects/list && $(count) == "$before" ]] || fail "first review should only record"
[[ $(tail -n 1 "$gd/oma-slot-objects/list") == end ]] || fail "record not closed"
cp "$gd/shallow" "$t/shallow.orig"

# 2: a review fetches (packs and loose objects), the next one removes exactly that
commit 4; commit 5 3
review
(( $(count) > before )) || fail "the review fetched nothing new"
ls "$gd/objects/pack" | grep -q '[.]pack$' && find "$gd/objects" -path '*/[0-9a-f][0-9a-f]/*' -type f | grep -q . ||
  fail "the review should leave both a pack and loose objects"
git -C base cat-file -e "$lint_main" || fail "fetched commit missing"
out=$(slot_clean)
[[ $out == "slot clean: "* ]] || fail "no clean line: $out"
[[ $(count) == "$before" ]] || fail "left $(count) object files, expected $before"
git -C base show-ref | grep -q refs/oma/ && fail "review/group refs kept"
[[ $(git -C base rev-parse refs/remotes/origin/main) == $(git -C "$t/base" rev-parse refs/remotes/origin/main) ]] ||
  fail "origin/main not put back"
[[ ! -e $gd/logs/refs/remotes/origin/main ]] || fail "origin/main reflog kept"
[[ $(git -C base config --get core.logAllRefUpdates) == false ]] || fail "reflogs not off"
[[ ! -e $gd/FETCH_HEAD ]] || fail "FETCH_HEAD kept"
cmp -s "$gd/shallow" "$t/shallow.orig" || fail "shallow file not restored"
git -C base cat-file -e "$lint_main" 2>/dev/null && fail "fetched commit still present"
git -C base fsck --no-progress --connectivity-only 2>"$t/fsck" || { cat "$t/fsck"; fail "fsck after clean"; }
git -C base rev-list --all >/dev/null 2>"$t/rl" || { cat "$t/rl"; fail "rev-list --all after clean"; }
git -C base status --porcelain >/dev/null 2>"$t/st" || { cat "$t/st"; fail "status after clean"; }
[[ -z $(cat "$t/st") ]] || { cat "$t/st"; fail "status complained"; }
git -C base diff --quiet --cached HEAD -- statements data content/proposals || fail "index not back at HEAD"
git -C base ls-files -s data/catalog.json | while read -r _ oid _; do git -C base cat-file -e "$oid" || fail "index blob missing"; done

# 3: the slot still works: the next review fetches (no dangling-ref noise) and reads, and is cleaned again
commit 6
git -C base fetch -q --depth 2 origin main 2>"$t/fe"; grep -q "valid object" "$t/fe" && { cat "$t/fe"; fail "dangling refs"; }
review
[[ $(git -C base show "$lint_main:data/catalog.json") == '{"c":"6"}' ]] || fail "second review read wrong main"
slot_clean >/dev/null
[[ $(count) == "$before" ]] || fail "second clean left objects"
git -C base fsck --no-progress --connectivity-only || fail "fsck after second clean"

# 4: off switch, cut record, gc in progress
commit 7; review; n=$(count)
MERGER_SLOT_CLEAN=0 slot_clean; [[ $(count) == "$n" ]] || fail "MERGER_SLOT_CLEAN=0 removed objects"
touch "$gd/gc.pid"; slot_clean; [[ $(count) == "$n" ]] || fail "cleaned during gc"; rm "$gd/gc.pid"
awk 'NR > 1 {print p} {p = $0}' "$gd/oma-slot-objects/list" > "$t/cut" && cp "$t/cut" "$gd/oma-slot-objects/list"; slot_clean; [[ $(count) == "$n" && ! -e $gd/oma-slot-objects ]] || fail "cut record used"
slot_clean; [[ -s $gd/oma-slot-objects/list && $(count) == "$n" ]] || fail "record not taken again"
slot_clean >/dev/null; [[ $(count) == "$n" ]] || fail "objects recorded after a cut record must stay"

# 4b: a process that outlived its review (works in the slot, names its .git or work_N/base) or a fresh lock: no
# cleanup this time; this review's own launcher and watchdog (the real shape: timeout ... bash base_N/tools/...) are not
base4=$n; commit 8; review; n=$(count)
if [[ -d /proc/self ]]; then
  # each process is orphaned (double fork), as a git that outlived the previous review is: not this shell's child
  orphan() { local dir=$1; shift; ( cd "$dir" && { "$@" python3 -c 'import time; time.sleep(30)' "${A[@]}" & echo $! > "$t/opid"; } ); sleep 0.3; }
  probe() { out=$(slot_clean); kill "$(cat "$t/opid")" 2>/dev/null || :; }
  A=(); orphan "$t/base_1" env; probe
  [[ $out == *"works in the slot"* && $(count) == "$n" ]] || fail "cleaned while a process was in the slot: $out"
  A=("--git-dir=$gd"); orphan "$t" env; probe
  [[ $out == *"names the slot"* && $(count) == "$n" ]] || fail "cleaned while --git-dir named it: $out"
  A=("$t/work_1/base/x"); orphan "$t" env; probe
  [[ $out == *"names the slot"* && $(count) == "$n" ]] || fail "cleaned while work_1/base named: $out"
  A=(); orphan "$t" env GIT_DIR="$gd"; probe
  [[ $out == *"names the slot"* && $(count) == "$n" ]] || fail "cleaned while GIT_DIR named it: $out"
  A=("$t/work_10/base/x"); orphan "$t" env; probe
  [[ $out == "slot clean: "*MB* ]] || fail "work_10 taken for work_1: $out"
  commit 9; review; n=$(count)
fi
# leftovers of a killed git (no process in the slot): locks, a temporary pack, a temporary object. They are removed,
# and the clean goes through (a ref lock would otherwise fail the ref transaction)
: > "$gd/shallow.lock"; : > "$gd/index.lock"; mkdir -p "$gd/refs/oma/review"; : > "$gd/refs/oma/review/head.lock"
head -c 4096 /dev/urandom > "$gd/objects/pack/tmp_pack_Ab12Cd"; mkdir -p "$gd/objects/ab"; : > "$gd/objects/ab/tmp_obj_Xy"
out=$(slot_clean)
[[ $out == "slot clean: "*", 5 leftover lock/tmp ("*"s)" && $out == *"lock:"* && $(count) == "$base4" ]] || fail "leftovers not cleared: $out ($(count))"
[[ -z $(find "$gd" \( -name '*.lock' -o -name 'tmp_*' \) ! -path "*/oma-slot-objects/*") ]] || fail "leftover kept"
git -C base fsck --no-progress --connectivity-only || fail "fsck after leftover clean"
commit 10; review; n=$(count)
# the real launcher: timeout -> bash base_1/tools/... (cmdline names the slot), an armed watchdog subshell forked
mkdir -p "$t/base_1/tools"; cp "$t/fn.sh" "$t/base_1/tools/fn.sh"
cat > "$t/base_1/tools/launch.sh" <<'L'
source "$(dirname "${BASH_SOURCE[0]}")/fn.sh"
( trap 'exit 0' TERM; sleep 30 & wait ) & w=$!
cd "$1" && slot_clean; kill "$w" 2>/dev/null; wait "$w" 2>/dev/null || :
L
out=$(timeout 60 bash "$t/base_1/tools/launch.sh" "$t/work_1")
[[ $out == "slot clean: "*MB* && $(count) == "$base4" ]] || fail "no clean under the real launcher: $out ($(count))"

# 5: after a refresh (rsync --delete from base) the record is gone and taken again
if command -v rsync >/dev/null; then
  rsync -a --delete "$t/base/" "$t/base_1/"
  [[ ! -e $gd/oma-slot-objects ]] || fail "refresh kept the record"
  slot_clean; [[ -s $gd/oma-slot-objects/list ]] || fail "no record after refresh"
fi
# 6: gc.auto forced to 0 when the record is taken
git -C base config gc.auto 50; rm -rf "$gd/oma-slot-objects"; slot_clean
[[ $(git -C base config --get gc.auto) == 0 ]] || fail "gc.auto not 0"
echo "PASS test_verdict_slot_clean"
