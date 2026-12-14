#!/usr/bin/env bash
# The loop's shards that take site claims (tools/batch_pr.sh SITE_CLAIM_SHARDS) and a site claim's reuse of the loop's
# whole map of this pass (tools/site_batch.sh reuse_open_paths). Quick: no git, no network.
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT

# 1. which shards claim: the block of tools/batch_pr.sh, run as it is
block=$(awk '/^    site_shards=\$\{SITE_CLAIM_SHARDS:-all\}/ { on = 1 } on { print } on && /^    fi$/ && ++f == 2 { exit }' "$ROOT/tools/batch_pr.sh")
[[ -n $block ]] || fail "the SITE_CLAIM_SHARDS block is not in tools/batch_pr.sh"
claims() {  # $1 SITE_CLAIM_SHARDS (or "-" unset), $2 shard -> the claims per pass left
  ( unset SITE_CLAIM_SHARDS; [[ $1 == - ]] || SITE_CLAIM_SHARDS=$1; shard=$2; SITE_CLAIMS_PER_PASS=1
    eval "$block" 2>/dev/null; echo "$SITE_CLAIMS_PER_PASS" )
}
[[ $(claims - 3) == 1 ]] || fail "unset: every shard claims, as before"
[[ $(claims all 3) == 1 ]] || fail "all: every shard claims"
[[ $(claims 0 0) == 1 ]] || fail "0: shard 0 claims"
[[ $(claims 0 1) == 0 && $(claims 0 5) == 0 ]] || fail "0: shards 1-5 take no claim"
[[ $(claims "0,2" 2) == 1 && $(claims "0, 2" 2) == 1 && $(claims "0,2" 1) == 0 ]] || fail "a list: its shards claim, no others"
[[ $(claims 10 1) == 0 && $(claims 1 10) == 0 && $(claims 10 10) == 1 ]] || fail "shard numbers match whole, not as text inside another"
[[ $(claims "0 3" 3) == 1 && $(claims "0 3" 0) == 1 && $(claims "0 3" 1) == 0 ]] || fail "space-separated numbers: a list"
[[ $(claims "ALL " 4) == 1 && $(claims " All" 4) == 1 ]] || fail "all, any case, spaces around: every shard"
[[ $(claims none 0) == 0 && $(claims NONE 3) == 0 ]] || fail "none: no shard claims"
[[ $(claims "0;1" 3) == 1 && $(claims "shard0" 2) == 1 && $(claims "0-1" 4) == 1 ]] || fail "a value that is no list: every shard claims (warned), never none"
[[ $(claims "0,,1" 1) == 1 && $(claims "0,,1" 2) == 0 ]] || fail "doubled commas: still the list 0,1"

# 2. reuse_open_paths
fn=$(sed -n '/^reuse_open_paths() {/,/^}/p' "$ROOT/tools/site_batch.sh")
[[ -n $fn ]] || fail "reuse_open_paths is not in tools/site_batch.sh"
log() { :; }
eval "$fn"
mk() { rm -rf "$T/m" "$T/bc"; mkdir -p "$T/m" "$T/bc"; printf 'statements/a.lean\t5\tx\t2026-12-01T00:00:00Z\n' > "$T/m/p"; echo 7 > "$T/m/p.missing"; echo 8 > "$T/m/p.nohead"; }
reuse() { ( BC=$T/bc; reuse_open_paths ) ; }
export SITE_MAP_REUSE_SECONDS=1800   # (the default is 0, never: checked below)
now=$(date +%s)
mk; OPEN_FROM_LOOP=1 BATCH_OPEN_PATHS=$T/m/p BATCH_OPEN_PATHS_AT=$now
export OPEN_FROM_LOOP BATCH_OPEN_PATHS BATCH_OPEN_PATHS_AT
echo stale > "$T/bc/open-paths.partial" 2>/dev/null || true
if reuse; then
  cmp -s "$T/m/p" "$T/bc/open-paths" && cmp -s "$T/m/p.missing" "$T/bc/open-paths.missing" && cmp -s "$T/m/p.nohead" "$T/bc/open-paths.nohead" ||
    fail "a whole fresh map: copied with its .missing and .nohead"
  [[ ! -e $T/bc/open-paths.partial ]] || fail "a reused whole map left a .partial behind"
else fail "a whole fresh map of the loop's list is reused"; fi
mk; touch "$T/m/p.partial"; reuse && fail "a partial map is built again, not reused"
mk; rm -f "$T/m/p.missing"; reuse && fail "a map without its .missing is not reused"
mk; BATCH_OPEN_PATHS_AT=$(( now - 1801 )) reuse && fail "a map older than SITE_MAP_REUSE_SECONDS is not reused"
mk; BATCH_OPEN_PATHS_AT=$(( now - 100 )) SITE_MAP_REUSE_SECONDS=60 reuse && fail "SITE_MAP_REUSE_SECONDS bounds the age"
mk; SITE_MAP_REUSE_SECONDS=0 reuse && fail "SITE_MAP_REUSE_SECONDS=0: never reused"
mk; ( unset SITE_MAP_REUSE_SECONDS; BC=$T/bc; reuse_open_paths ) && fail "SITE_MAP_REUSE_SECONDS unset: never reused (the default)"
mk; BATCH_OPEN_PATHS_AT=0 reuse && fail "no time (the map could not be built): not reused"
mk; BATCH_OPEN_PATHS_AT=$(( now + 600 )) reuse && fail "a time in the future: not reused"
mk; BATCH_OPEN_PATHS=unavailable reuse && fail "unavailable: not reused"
mk; OPEN_FROM_LOOP=0 reuse && fail "a list other than the loop's (shared or listed here): the map is built again"
mk; ( unset BATCH_OPEN_PATHS; BC=$T/bc; reuse_open_paths ) && fail "no loop map (a lane): built as before"

# 3. wiring
grep -q 'SITE_CLAIM_SHARDS: ${{ vars.SHARD_SITE_SHARDS || '"'0,1'"' }}' "$ROOT/.github/workflows/batch-pr.yml" || fail "batch-pr.yml passes SITE_CLAIM_SHARDS (variable SHARD_SITE_SHARDS, default 0,1)"
grep -q 'open_listed && { reuse_open_paths || build_open_paths ' "$ROOT/tools/site_batch.sh" || fail "site_batch.sh tries the loop's map before building one"
grep -q 'BATCH_OPEN_PATHS_AT=$(date +%s)' "$ROOT/tools/batch_pr.sh" || fail "batch_pr.sh stamps its map's time"

# 4. the kept file lists read back (tools/batch_lib.sh build_open_paths): a path named like the end line is a path; a
# write that fails fails the map
G0=$T/g; mkdir -p "$G0"
( set -e; cd "$G0"; export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
  git init -q -b main src; cd src; echo a > a; git add a; git commit -qm base
  git checkout -q -b pr; echo e > "oma-open-map end"; mkdir proofs; echo x > proofs/x.lean; for i in 1 2 3 4 5 6 7 8; do echo "$i" > "proofs/p$i.lean"; done; git add -A; git commit -qm pr
  git checkout -q main; cd ..; git clone -q --bare src origin.git; git -C origin.git fetch -q ../src pr:refs/pull/101/head
  git clone -q origin.git ws ) >/dev/null 2>&1 || fail "test repo"
echo "101 alice 2026-12-01T00:00:00Z" > "$T/q"
mapped() {  # $1 out
  ( WS=$G0/ws BATCH_MAP_KEEP=$G0/keep; export BATCH_MAP_KEEP; source "$ROOT/tools/batch_lib.sh"
    GIT_NO_LAZY_FETCH= build_open_paths "$T/q" "$1" 2>/dev/null )
}
mapped "$T/o1" && grep -q '^proofs/x.lean	101	' "$T/o1" || fail "first read: proofs/x.lean in the map"
ls "$G0/keep" 2>/dev/null | grep -qE '^[0-9a-f]{40}$' || fail "first read: the head's file list kept"
mapped "$T/o2" && grep -q '^proofs/x.lean	101	' "$T/o2" && grep -q '^oma-open-map end	101	' "$T/o2" ||
  fail "kept list read back: a file named 'oma-open-map end' stopped the read ($(tr '\n' '|' < "$T/o2"))"
cmp -s "$T/o1" "$T/o2" || fail "kept list read back differs from the first read"
# a count written with a leading zero ("010", read as decimal by _open_map_valid) reads all 10 paths, not octal 8
e=$(ls "$G0/keep" | grep -E '^[0-9a-f]{40}$' | head -1)
[[ $(head -1 "$G0/keep/$e" | awk '{ print $5 }') == 10 ]] || fail "test entry: 10 paths expected"
# (and one _open_map_valid does not take as written, e.g. "0000000010", is read again from the head, never the whole map
# unavailable)
for pad in 010 0000000010; do
  sed -i.bak "1s/ [0-9]*\$/ $pad/" "$G0/keep/$e" && rm -f "$G0/keep/$e.bak"
  mapped "$T/o3" && cmp -s "$T/o1" "$T/o3" || fail "a zero-padded path count ($pad): $(wc -l < "$T/o3" 2>/dev/null) of 10 paths read"
  [[ -f $G0/keep/$e ]] || fail "test entry gone after $pad"
done
if [[ -w /dev/full ]]; then
  mkdir -p "$T/full"; ln -s /dev/full "$T/full/map"
  mapped "$T/full/map" && fail "a write that fails (disk full): the map is not returned as read"
fi

(( FAILS == 0 )) && echo "batch site shards: ok" || { echo "batch site shards: $FAILS FAILED"; exit 1; }
