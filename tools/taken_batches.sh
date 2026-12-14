#!/usr/bin/env bash
# taken_batches.sh <git checkout> <out>: the newest shared list of open "[batch]" pull requests and their files, for the
# desk's list of taken problems (tools/merger_loop.sh publish_pending -> tools/pending_items.py).
#
# The batch job already lists every open batch with its files and shares the list as a tag
# (refs/tags/oma-open-batches/list/<at>: files "queue", "paths", "meta"; tools/batch_lib.sh shared_open_batches). This
# reads that tag with git only: one ls-remote and one small fetch, no GitHub search (whose secondary rate limit the
# batch job already fights), no API budget. Writes <out> ("<n> <author> <opened>" lines), <out>.paths ("<n>\t<path>")
# and <out>.at (the list's epoch). A list older than TAKEN_BATCHES_MAX_AGE (7200 s), none at all, or any failure: exit 1
# and empty files; the caller then publishes without batch rows, as before (fail open). The caller keeps only batches
# its own listing still shows open, so a batch closed since the list was made never holds a problem.
#
# <git checkout> is only READ (its origin URL and, from its own config, the checkout's auth header): nothing is fetched
# into it, no ref is written there, and no gc or maintenance runs (it is the merger's shallow base, which its refresh
# fetches under a lock). The fetch goes into a bare repository of its own, made under TMPDIR for this run and deleted on
# exit, on failure and when the run is stopped (the caller's timeout sends TERM: the git in flight is stopped too).
set -uo pipefail
WS=$1 out=$2
: > "$out" && : > "$out.paths" && : > "$out.at" || exit 1
tmp="" child=""
cleanup() {
  [[ -z $child ]] || kill "$child" 2>/dev/null
  [[ -z $tmp ]] || rm -rf -- "$tmp"
}
trap cleanup EXIT
trap 'echo "taken batches: stopped" >&2; : > "$out"; : > "$out.paths"; : > "$out.at"; exit 143' TERM INT HUP
fail() { echo "taken batches: $*" >&2; : > "$out"; : > "$out.paths"; : > "$out.at"; exit 1; }
# a step in the background and waited for, so that a TERM is handled at once (bash runs a trap only between commands)
run() { "$@" & child=$!; wait "$child"; local rc=$?; child=""; return "$rc"; }
max=${TAKEN_BATCHES_MAX_AGE:-7200}; [[ $max =~ ^[0-9]{1,6}$ ]] || max=7200
url=$(git -C "$WS" config --get remote.origin.url 2>/dev/null) && [[ -n $url ]] || fail "no origin in $WS"
# The checkout's own auth header (actions/checkout keeps it in the checkout's config), passed by environment, never on a
# command line; other settings of the checkout are not taken.
n=${GIT_CONFIG_COUNT:-0}; [[ $n =~ ^[0-9]{1,3}$ ]] || n=0
while IFS= read -r -d '' kv; do
  export "GIT_CONFIG_KEY_$n=${kv%%$'\n'*}" "GIT_CONFIG_VALUE_$n=${kv#*$'\n'}"; n=$(( n + 1 ))
done < <(git -C "$WS" config --local --includes -z --get-regexp '^http\..*\.extraheader$' 2>/dev/null)
export GIT_CONFIG_COUNT=$n
tmp=$(mktemp -d "${TMPDIR:-/tmp}/taken-batches.XXXXXX") || fail "no temporary directory"
G=(git -C "$tmp/git" -c gc.auto=0 -c maintenance.auto=false -c fetch.writeCommitGraph=false -c core.hooksPath=/dev/null)
run git init -q --bare "$tmp/git" || fail "no temporary repository"
run timeout -k 5 60 "${G[@]}" ls-remote --refs --tags "$url" 'refs/tags/oma-open-batches/list/*' > "$tmp/refs" 2>/dev/null ||
  fail "the shared lists could not be read"
now=$(date +%s)
at=$(sed -nE 's#^[0-9a-f]{40}[[:space:]]+refs/tags/oma-open-batches/list/([1-9][0-9]{8,10})$#\1#p' "$tmp/refs" |
  awk -v lim=$(( now + 60 )) '$1 <= lim' | sort -n | tail -1)
[[ -n $at ]] || fail "no shared list"
(( now - at <= max )) || fail "the newest shared list is $(( now - at )) s old (over $max)"
r=refs/oma/taken-list
run timeout -k 5 120 "${G[@]}" fetch -q --no-tags --depth 1 "$url" "+refs/tags/oma-open-batches/list/$at:$r" 2>/dev/null ||
  fail "list/$at could not be fetched"
run timeout -k 5 60 "${G[@]}" cat-file blob "$r:meta" > "$tmp/meta" 2>/dev/null && meta=$(< "$tmp/meta") &&
  run timeout -k 5 120 "${G[@]}" cat-file blob "$r:queue" > "$out" 2>/dev/null &&
  run timeout -k 5 120 "${G[@]}" cat-file blob "$r:paths" > "$out.paths" 2>/dev/null ||
  fail "list/$at could not be read"
lines=$(wc -l < "$out")
if [[ $meta != "at $at count $lines" ]] || grep -qvE '^[1-9][0-9]* [^ ]+ [^ ]+' "$out" ||
   grep -qvE $'^[1-9][0-9]*\t[^\t]+$' "$out.paths"; then
  fail "list/$at fails its checks"
fi
echo "$at" > "$out.at"
echo "taken batches: list/$at ($lines batches, $(wc -l < "$out.paths") files)" >&2
