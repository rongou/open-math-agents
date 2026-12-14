#!/usr/bin/env bash
# Pull requests that have a merge ref, while .github/batch-head-routes is on main (batch_check.sh describe_merge_heads):
# a merge commit M is read through its head only when that is provably the same answer (tools/batch_heads.py merges:
# GitHub's merge of the current head, M^1 on main, the head's one parent an ancestor of M^1, M's tree not M^1's, and
# one added file not on main). Only M and its parents are read as commit objects (no trees), so the census and the
# owning shard never fetch M's trees or main as GitHub merged it. Everything else (two paths, a changed file, a file
# main got since, two commits, a merge ref computed for an older head, a head stacked on another pull request's head
# that main got after M was computed, a file main as merged already had and has dropped since, another base branch)
# fetches its merge commit as before. The answers are the same as with the file deleted (today's path): the census
# routes, the shard's meta.tsv, its picks in order, prepare()'s diff, file and early verdicts, and the filed-early rule
# (main as GitHub merged it).
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap '[[ -n ${KEEP:-} ]] || rm -rf "$T"' EXIT
src="$T/source"
g() { git -C "$src" "$@"; }
git init -qb main "$src"
g config user.name Fixture; g config user.email fixture@example.invalid
g config uploadpack.allowFilter true; g config uploadpack.allowAnySHA1InWant true
mkdir -p "$src/tools" "$src/proofs" "$src/statements" "$src/reductions" "$src/data" "$src/.github"
cp "$repo/tools/batch_heads.py" "$repo/tools/batch_routes.py" "$repo/tools/batch_check.sh" "$repo/tools/prooflen.py" "$src/tools/"
cp "$repo/.github/batch-head-routes" "$src/.github/"
printf 'theorem old : True := by\n  trivial\n  -- a long proof\n' > "$src/proofs/Old.lean"
echo s > "$src/statements/S.lean"; touch "$src/data/.keep" "$src/reductions/.keep"
g add -A; g commit -qm base; BASE=$(g rev-parse HEAD)
for i in 1 2; do echo "$i" > "$src/statements/main$i.lean"; g add -A; g commit -qm "main $i"; done
MAIN=$(g rev-parse HEAD)

pull() {  # number, then files to add (path=content); one commit on BASE; GitHub's merge into main as refs/pull/N/merge
  local pr=$1 op; shift
  g switch -q --detach "$BASE"
  for op; do mkdir -p "$src/$(dirname "${op%%=*}")"; printf '%s\n' "${op#*=}" > "$src/${op%%=*}"; done
  g add -A; g commit -qm "#$pr"; g update-ref "refs/pull/$pr/head" HEAD
  g switch -q --detach main; g merge -q --no-ff --no-edit -m "merge #$pr" "refs/pull/$pr/head"
  g update-ref "refs/pull/$pr/merge" HEAD; g switch -q main
}
pull 201 proofs/a.lean=a                        # proved from its head
pull 202 statements/b.lean=b                    # proved from its head
pull 203 proofs/c.lean=c junk.txt=x             # two paths: merge commit
pull 204 'proofs/Old.lean=theorem old : True := trivial'   # a changed (shorter) proof: merge commit
pull 205 proofs/late.lean=pr                    # main gets this file after the merge was computed: merge commit
pull 206 proofs/d.lean=d                        # a second commit on top: merge commit
g switch -q --detach refs/pull/206/head; echo d2 > "$src/proofs/d.lean"; g commit -qam "#206 again"
g update-ref refs/pull/206/head HEAD
g switch -q --detach main; g merge -q --no-ff --no-edit -m "merge #206" refs/pull/206/head; g update-ref refs/pull/206/merge HEAD
pull 207 proofs/e.lean=e                        # then the head moves: a merge ref of an older head (not picked)
g switch -q --detach "$BASE"; echo e2 > "$src/proofs/e.lean"; g add -A; g commit -qm "#207 moved"
g update-ref refs/pull/207/head HEAD
pull 208 proofs/X.lean=x                        # proved from its head; its statement lands on main later (filed early)
# #209 (the reviewer's counterexample): stacked on #210's head X, not on main. GitHub computes its merge while X is not
# on main (M^1..M: x210 and y209, "exactly one file"); then the merger merges #210 with X as second parent, so X is on
# main and X..head is one added file: the head alone is proved, but X is not an ancestor of M^1. Merge commit.
g switch -q --detach "$BASE"; echo x > "$src/proofs/x210.lean"; g add -A; g commit -qm "#210"; X=$(g rev-parse HEAD)
echo y > "$src/proofs/y209.lean"; g add -A; g commit -qm "#209"; g update-ref refs/pull/209/head HEAD
g switch -q --detach main; g merge -q --no-ff --no-edit -m "merge #209" refs/pull/209/head; g update-ref refs/pull/209/merge HEAD
g switch -q main; g merge -q --no-ff --no-edit -m "merge #210" "$X"
# #211: main as GitHub merged it already had the very same file (M's tree is M^1's, M^1..M empty: no meta row, no route,
# no pick; prepare() says "exactly one file"); main drops the file afterwards, so the head alone is proved. Merge commit.
printf 'g\n' > "$src/proofs/gone.lean"; g add -A; g commit -qm "main gets gone.lean"
pull 211 proofs/gone.lean=g
g rm -q proofs/gone.lean; g commit -qm "main drops gone.lean"
# #212: a merge ref computed against another base branch (its M^1 is not on main). Merge commit.
g switch -q -c dev "$BASE"; echo dev > "$src/data/dev.txt"; g add -A; g commit -qm "dev only"
g switch -q --detach "$BASE"; echo f > "$src/proofs/f212.lean"; g add -A; g commit -qm "#212"; g update-ref refs/pull/212/head HEAD
g switch -q --detach dev; g merge -q --no-ff --no-edit -m "merge #212 into dev" refs/pull/212/head; g update-ref refs/pull/212/merge HEAD
g switch -q main
echo main > "$src/proofs/late.lean"; g add -A; g commit -qm "main gets late.lean"
H() { g rev-parse "refs/pull/$1/head"; }
M() { g rev-parse "refs/pull/$1/merge"; }
export SHARD=0 SHARDS=1 BATCH_CENSUS="$T/no-census"

clone() { rm -rf "$1"; git clone -q --depth 1 --filter=blob:none "file://$src" "$1"; }   # blobless, like actions/checkout

# --- census: the same exact routes, the merge commits of proved heads never fetched ---------------------------------
census() {  # $1 name
  export WS="$T/$1-census-ws" BC="$T/$1-census-bc"; clone "$WS"
  bash "$repo/tools/batch_check.sh" discover /dev/null /dev/null /dev/null "$T/$1-discovery.tsv" > "$T/$1-census.log" 2>&1 ||
    { cat "$T/$1-census.log"; exit 1; }
  sort -o "$T/$1-discovery.tsv" "$T/$1-discovery.tsv"
}
# --- shard: meta.tsv, every pick in order, prepare() for each ---------------------------------------------------------
shard() {  # $1 name
  export WS="$T/$1-ws" BC="$T/$1-bc"; clone "$WS"; rm -rf "$BC"; mkdir -p "$BC"
  (
    source <(sed '/^case "\$CMD" in/,$d' "$repo/tools/batch_check.sh")
    declare -a LANE_ITEM=()
    touch "$BC/meta.tsv" "$BC/done.tsv"; load_worker_routes; read_open_refs; describe 2> "$BC/describe.log"
    : > "$T/$1-picks.txt"; n=0
    while pick=$(pick "$n") && [[ -n $pick ]]; do
      read -r P H M <<< "$pick"; echo "$pick" >> "$T/$1-picks.txt"; printf '%s\t%s\t1\n' "$P" "$H" >> "$BC/done.tsv"
      W="$T/$1-w/$P"; rc=0; prepare "$W" "$P" "$M" || rc=$?
      { echo "rc $rc"; cat "$W/diff.txt"; [[ ! -s $W/file ]] || { cat "$W/file"; echo; git hash-object "$W/root/$(cat "$W/file")"; }
        [[ $rc != 0 ]] || cat "$W/verdict.json"; } > "$T/$1-prepare-$P.txt"
      n=$(( n + 1 ))
    done
    # #211 is never picked (its merge commit changes nothing): prepare() it by hand, through what describe left for it
    W="$T/$1-w/211"; rc=0; prepare "$W" 211 "$(M 211)" || rc=$?
    { echo "rc $rc"; cat "$W/diff.txt"; [[ $rc != 0 ]] || cat "$W/verdict.json"; } > "$T/$1-prepare-211.txt"
  )
  sort "$BC/meta.tsv" | cut -f1,2,4- > "$T/$1-meta.txt"   # (the head time column is the same commit either way)
}
census on; shard on
# The long-running worker reads the raw parents and trees in its commits-only
# store. It can leave out #207 (stale) and #211 (empty) without a verdict.
(
  export WS="$T/fast-ws" BC="$T/fast-bc"; clone "$WS"
  source <(sed '/^case "\$CMD" in/,$d' "$repo/tools/batch_check.sh") worker
  declare -a LANE_ITEM=()
  touch "$BC/meta.tsv"
  load_worker_routes; read_open_refs; describe
  [[ $(cut -d' ' -f1 "$BC/merge_ineligible.txt" | sort -n | tr '\n' ' ') == "207 211 " ]]
  for pr in 207 211; do
    ! git -C "$WS" rev-parse -q --verify "refs/oma/m/$pr" >/dev/null || exit 1
  done
  n=0
  while pick=$(pick "$n") && [[ -n $pick ]]; do
    read -r P H M <<< "$pick"; echo "$pick" >> "$T/fast-picks.txt"
    printf '%s\t%s\t1\n' "$P" "$H" >> "$BC/done.tsv"
    n=$(( n + 1 ))
  done
  cmp "$T/fast-picks.txt" "$T/on-picks.txt"
  # A current merge ref for the same PR must be considered on the next pass.
  old=$(M 207)
  updated=$(g commit-tree "$(H 207)^{tree}" -p "$BASE" -p "$(H 207)" -m "updated merge")
  g update-ref refs/pull/207/merge "$updated"
  read_open_refs; describe
  [[ $(pick 2) == "207 $(H 207) $updated" ]]
  g update-ref refs/pull/207/merge "$old"
)
g rm -q .github/batch-head-routes; g commit -qm "head routes off"
census off; shard off

# the same answers through the heads as through the merge commits
cmp "$T/on-discovery.tsv" "$T/off-discovery.tsv"
[[ $(wc -l < "$T/on-discovery.tsv") == 9 ]]   # no route: #207 (a merge of an older head), #211 (changes nothing)
cmp "$T/on-meta.txt" "$T/off-meta.txt"
cmp "$T/on-picks.txt" "$T/off-picks.txt"
[[ $(cut -d' ' -f1 "$T/on-picks.txt" | sort -n | tr '\n' ' ') == "201 202 203 204 205 206 208 209 212 " ]] || { cat "$T/on-picks.txt"; exit 1; }
for pr in 201 202 203 204 205 206 208 209 211 212; do cmp "$T/on-prepare-$pr.txt" "$T/off-prepare-$pr.txt"; done
grep -q '^A'$'\t''proofs/a.lean$' "$T/on-prepare-201.txt"
grep -q 'already proved: proofs/late.lean is on main' "$T/on-prepare-205.txt"
grep -q 'exactly one file' "$T/on-prepare-203.txt"
# the counterexamples: the same verdict as through the merge commit, in both modes
for pr in 209 211; do
  grep -q '^rc 0$' "$T/on-prepare-$pr.txt" && grep -q 'exactly one file' "$T/on-prepare-$pr.txt" || { cat "$T/on-prepare-$pr.txt"; exit 1; }
done
! grep -q "$(M 211)" "$T/on-meta.txt" && ! grep -q "$(H 211)" "$T/on-bc/via-head.tsv"
grep -q '^A'$'\t''proofs/y209.lean$' "$T/on-prepare-209.txt" && grep -q '^A'$'\t''proofs/x210.lean$' "$T/on-prepare-209.txt"
grep -q '^rc 1$' "$T/on-prepare-212.txt" && grep -q '^A'$'\t''proofs/f212.lean$' "$T/on-prepare-212.txt"
# ... though their heads alone are proved (so the head route would have answered differently)
git -C "$T/on-ws" fetch -q --no-tags --depth 2 origin "+$(H 209):refs/test/209" "+$(H 211):refs/test/211"
printf '209 %s\n211 %s\n' "$(H 209)" "$(H 211)" |
  python3 -I "$repo/tools/batch_heads.py" describe "$T/on-ws" "$T/on-bc/graph.git" "$(git -C "$T/on-ws" rev-parse HEAD)" > "$T/alone.txt"
[[ $(cut -f3 "$T/alone.txt" | tr '\n' ' ') == "proofs/y209.lean proofs/gone.lean " ]] || { cat "$T/alone.txt"; exit 1; }
# the picks name GitHub's merge commit (the verdict's "merge"), whichever commit was read
grep -q "^201 $(H 201) $(M 201)$" "$T/on-picks.txt"

# what was fetched: for proved heads the merge commit alone (no tree) in its own store, the head and its parent in WS
for name in on-census on; do
  ws="$T/$name-ws"; bc="$T/$name-bc"; [[ $name == on ]] || { ws="$T/on-census-ws"; bc="$T/on-census-bc"; }
  for pr in 201 202 208; do
    ! git -C "$ws" rev-parse -q --verify "refs/oma/m/$pr" > /dev/null || { echo "$name fetched the merge commit of #$pr"; exit 1; }
    git -C "$ws" rev-parse -q --verify "refs/oma/h/$pr" > /dev/null
    git --no-lazy-fetch -C "$bc/merges.git" cat-file -e "$(M $pr)"
    ! git --no-lazy-fetch -C "$bc/merges.git" cat-file -e "$(M $pr)^{tree}" 2>/dev/null || { echo "merge tree of #$pr fetched"; exit 1; }
  done
  for pr in 203 204 205 206 207 209 211 212; do git -C "$ws" rev-parse -q --verify "refs/oma/m/$pr" > /dev/null; done
done
grep -q "heads: 3 of 11 merge refs described from their heads" "$T/on-bc/describe.log" || { cat "$T/on-bc/describe.log"; exit 1; }
[[ ! -e "$T/off-bc/merges.git" && ! -e "$T/off-census-bc/merges.git" ]]

# --- filed early: main as GitHub merged it decides, as through the merge commit ---------------------------------------
# #208's statement lands on main after GitHub computed its merge; a rejection for the missing statement is published
# (the merger closes it), not rechecked against today's main. The merge commit is fetched for this, and only now.
g switch -q main; echo statement > "$src/statements/X.lean"; g add -A; g commit -qm "main gets statements/X.lean"
for name in on off; do
  (
    export WS="$T/$name-ws" BC="$T/$name-bc"; W="$T/$name-early"
    source <(sed '/^case "\$CMD" in/,$d' "$repo/tools/batch_check.sh")
    mkdir -p "$W/root"; printf 'proofs/X.lean' > "$W/file"
    jq -n '{verdict:"rejected",reason:"missing prerequisite",missingPrerequisite:"statements/X.lean"}' > "$W/verdict.json"
    : > "$BC/verdicts.jsonl"; : > "$BC/done.tsv"
    record "$W" 208 "$(M 208)" "$(H 208)" > /dev/null
    [[ $RECORDED == 1 ]]
    jq -c 'del(.t)' "$BC/verdicts.jsonl" > "$T/$name-early.json"
  )
done
cmp "$T/on-early.json" "$T/off-early.json"
jq -e --arg m "$(M 208)" '.verdict == "rejected" and .merge == $m' "$T/on-early.json" > /dev/null
git -C "$T/on-ws" rev-parse -q --verify refs/oma/m/208 > /dev/null
echo "batch merge heads: same routes, meta, picks, prepare and filed-early verdicts as through merge commits (stacked head, file main as merged had, other base branch included); merge trees fetched only where a head is not provably the same; stale merge refs untouched: passed."
