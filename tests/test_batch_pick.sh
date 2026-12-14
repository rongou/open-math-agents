#!/usr/bin/env bash
# pick() in tools/batch_check.sh: one pick in three takes the freshest group, one the freshest among heads older than
# the census minus 15 minutes (check-proof had time to answer those, so what is left has no verdict at all), one the
# oldest pull request. Without a readable census cursor, or with no settled head, the second falls back to the first.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export BC="$T/bc" WS="$T/ws" BATCH_CENSUS="$T/census" SHARD=0 SHARDS=1
mkdir -p "$BC" "$WS" "$BATCH_CENSUS"
mkdir -p "$WS/tools"
cp "$repo/tools/batch_routes.py" "$WS/tools/"
sed '/^case "$CMD" in/,$d' "$repo/tools/batch_check.sh" > "$T/shard.sh"
source "$T/shard.sh"
declare -a LANE_ITEM=()
now=$(date -u +%s)
h() { printf '%040d' "$1"; }
iso() { date -u -d "@$1" +%Y-%m-%dT%H:%M:%SZ; }
# PR 1: oldest; PR 2: committed 5.5 h ago; PR 3: committed after the census (an hour ago); one file each
printf '1 %s m1\n2 %s m2\n3 %s m3\n' "$(h 1)" "$(h 2)" "$(h 3)" > "$BC/open.txt"
printf 'm1\t%s\t%d\t1\tproofs/a.lean\t1\nm2\t%s\t%d\t1\tproofs/b.lean\t1\nm3\t%s\t%d\t1\tproofs/c.lean\t1\n' \
  "$(h 1)" $((now - 50000)) "$(h 2)" $((now - 20000)) "$(h 3)" $((now - 100)) > "$BC/meta.tsv"
iso $((now - 3600)) > "$BATCH_CENSUS/cursor"
[[ $(pick 0) == "3 $(h 3) m3" ]]   # freshest
[[ $(pick 1) == "2 $(h 2) m2" ]]   # freshest the census could see
[[ $(pick 2) == "1 $(h 1) m1" ]]   # oldest
[[ $(pick 4) == "2 $(h 2) m2" && $(pick 3) == "3 $(h 3) m3" ]]
# a head 10 minutes older than the census is still within check-proof's window: not settled
iso $((now - 100 + 600)) > "$BATCH_CENSUS/cursor"; [[ $(pick 1) == "2 $(h 2) m2" ]]
iso $((now - 100 + 900)) > "$BATCH_CENSUS/cursor"; [[ $(pick 1) == "3 $(h 3) m3" ]]   # exactly 15 min: settled
# no settled head: the freshest; no cursor or an unreadable one: the freshest
iso $((now - 60000)) > "$BATCH_CENSUS/cursor"; [[ $(pick 1) == "3 $(h 3) m3" ]]
echo garbage > "$BATCH_CENSUS/cursor"; [[ $(pick 1) == "3 $(h 3) m3" ]]
rm "$BATCH_CENSUS/cursor"; [[ $(pick 1) == "3 $(h 3) m3" ]]
# answered heads (rej.tsv, done.tsv) are never picked
iso $((now - 3600)) > "$BATCH_CENSUS/cursor"
printf '2\t%s\t%s\n' "$(h 2)" "$(iso $((now - 20000)))" > "$BC/rej.tsv"
[[ $(pick 1) == "1 $(h 1) m1" ]]

# PRs 3 and 4 compete for PR 1's proof file. An accepted PR keeps its path
# even without a receipt snapshot or unrelated work.
: > "$BC/rej.tsv"
rm "$BATCH_CENSUS/cursor"
sed 's|proofs/c.lean|proofs/a.lean|' "$BC/meta.tsv" > "$BC/competing.tsv"
mv "$BC/competing.tsv" "$BC/meta.tsv"
printf '4 %s m4\n' "$(h 4)" >> "$BC/open.txt"
printf 'm4\t%s\t%d\t1\tproofs/a.lean\t1\n' "$(h 4)" "$now" >> "$BC/meta.tsv"
mkdir "$BC/accepted"
printf 'proofs/a.lean\n' > "$BC/accepted/file"
printf '{"verdict":"accepted"}\n' > "$BC/accepted/verdict.json"
record "$BC/accepted" 1 m1 "$(h 1)" > /dev/null
# Workers inherit done.tsv, never the previous worker's recent-accepts.tsv.
publish_now > /dev/null
cp "$BC/pub/done.tsv" "$BC/done.tsv"
rm -f "$BC/recent-accepts.tsv"
cp "$BC/done.tsv" "$T/accepted"
cp "$BC/open.txt" "$T/open"
[[ $(pick 0) == "2 $(h 2) m2" && $(pick 1) == "2 $(h 2) m2" ]]
[[ $(pick 2) == "2 $(h 2) m2" ]]
sed '/^2 /d' "$T/open" > "$BC/open.txt"
[[ -z $(pick 0) && -z $(pick 1) && -z $(pick 2) ]]
cp "$T/open" "$BC/open.txt"

# A changed head, a completed review, or explicit recheck of the first PR releases the hold.
sed "s/^1 $(h 1) m1/1 $(h 5) m1/" "$T/open" > "$BC/open.txt"
[[ $(pick 0) == "3 $(h 3) m3" ]]
cp "$T/open" "$BC/open.txt"
printf '1\t%s\n' "$(h 1)" > "$BC/reviewed.tsv"
[[ $(pick 0) == "3 $(h 3) m3" ]]
rm "$BC/reviewed.tsv"
awk -v t="$((now - 600))" 'BEGIN {OFS="\t"} {$3=t; print}' "$T/accepted" > "$BC/done.tsv"
[[ $(pick 0) == "2 $(h 2) m2" ]]   # ten minutes is not a merger receipt
cut -f1-3 "$BC/done.tsv" > "$BC/recheck.tsv"
[[ $(pick 2) == "1 $(h 1) m1" ]]
# During recovery the verified previous path must keep priority until the
# refreshed merge metadata returns, even if a stale individual failure exists.
sed 's/ m1$/ refreshed/' "$T/open" > "$BC/open.txt"
[[ $(pick 0) == "2 $(h 2) m2" ]]
cp "$T/open" "$BC/open.txt"
printf '1\t%s\twhen\n' "$(h 1)" > "$BC/rej.tsv"
[[ $(pick 2) == "1 $(h 1) m1" ]]
(
  cp "$BC/meta.tsv" "$T/meta"
  : > "$BC/meta.tsv"
  describe_window() { :; }
  describe_pending() { :; }
  describe
  grep -Fxq "1 $(h 1) m1" "$BC/new.txt"
  cp "$T/meta" "$BC/meta.tsv"
)
: > "$BC/rej.tsv"
rm "$BC/recheck.tsv"
printf '1\t%s\t%d\n' "$(h 1)" "$now" > "$BC/done.tsv"   # no acceptance flag

# Recent exact green hints work outside the original eight shards. An explicit
# request to recover a missing verdict takes precedence over either hint.
printf '%d\n3\t%s\n' "$now" "$(h 3)" > "$BATCH_CENSUS/green-queue.tsv"
[[ $(pick 0) == "2 $(h 2) m2" ]]
cp "$T/accepted" "$BC/done.tsv"
printf '3\t%s\t%d\n' "$(h 3)" "$now" > "$BC/recheck.tsv"
[[ $(pick 0) == "2 $(h 2) m2" ]]   # rechecking PR 3 cannot jump an accepted PR 1

rm "$BC/recheck.tsv" "$BATCH_CENSUS/green-queue.tsv"
# A damaged receipt may never release priority. A retry or unrelated proof can proceed.
printf '1\t%s\textra\n' "$(h 1)" > "$BC/reviewed.tsv"
[[ $(pick 0) == "2 $(h 2) m2" ]]
rm "$BC/reviewed.tsv"
# An exact current head matters. Closed PRs and unrelated paths cannot reserve this file.
sed '/^1 /d' "$T/open" > "$BC/open.txt"
[[ $(pick 0) == "3 $(h 3) m3" ]]

cp "$T/open" "$BC/open.txt"
# A delayed artifact must not erase a newer acceptance, nor does a damaged
# receipt count as an unrelated valid snapshot. Truncated metadata is ignored.
cut -f1-3 "$T/accepted" >> "$BC/done.tsv"
printf '1\t%s\t1\n' "$(h 1)" >> "$BC/done.tsv"
printf 'bad\t\377\n' > "$BC/reviewed.tsv"
printf 'm3\t%s\t10\t1\n' "$(h 3)" >> "$BC/meta.tsv"
[[ $(pick 0) == "2 $(h 2) m2" ]]
rm "$BC/reviewed.tsv"
publish_now > /dev/null
cmp "$T/accepted" "$BC/pub/done.tsv"
# Three faults publish a fault, never a rejection or an acceptance. A lost
# recheck must not free a known proof path even if the latest diff is missing.
(
  export BC="$T/faults"
  mkdir -p "$BC"
  cp "$T/open" "$BC/open.txt"
  awk 'BEGIN {OFS="\t"} {$3=1; print}' "$T/accepted" > "$BC/done.tsv"
  cp "$T/meta" "$BC/meta.tsv"
  cut -f1-3 "$BC/done.tsv" > "$BC/recheck.tsv"
  printf '{"verdict":"fault"}\n' > "$BC/verdict.json"
  for attempt in 1 2 3; do record "$BC" 1 m1 "$(h 1)" > /dev/null; done
  jq -se 'length == 1 and .[0].verdict == "fault"' "$BC/verdicts.jsonl" > /dev/null
  [[ $(pick 2) == "2 $(h 2) m2" ]]
  sed 's/ m1$/ refreshed/' "$T/open" > "$BC/open.txt"
  [[ $(pick 0) == "2 $(h 2) m2" ]]
)
# A green individual check holds only its matching proof until rechecked.
printf '1\t%s\t1\tgreen\n' "$(h 1)" > "$BC/done.tsv"
cp "$BC/done.tsv" "$BC/rej.tsv"
[[ $(pick 0) == "2 $(h 2) m2" ]]
# A shard publishing the original status last must not erase the resolved path.
printf '1\t%s\t1\tgreen\n' "$(h 1)" >> "$BC/done.tsv"
publish_now > /dev/null
grep -q $'\t1\tproofs/' "$BC/pub/done.tsv"
# Retain the verified path if GitHub refreshes the merge ref at the same head.
sed 's/ m1$/ refreshed/' "$T/open" > "$BC/open.txt"
[[ $(pick 0) == "2 $(h 2) m2" ]]
cp "$T/open" "$BC/open.txt"
cut -f1-3 "$BC/done.tsv" > "$BC/recheck.tsv"
[[ $(pick 2) == "1 $(h 1) m1" ]]
# A rejected recheck releases the file even with unrelated receipts.
printf '{"verdict":"rejected"}\n' > "$BC/accepted/verdict.json"
record "$BC/accepted" 1 m1 "$(h 1)" > /dev/null
printf '9\t%s\n' "$(h 9)" > "$BC/reviewed.tsv"
[[ $(pick 0) == "3 $(h 3) m3" ]]
rm "$BC/recheck.tsv"
: > "$BC/rej.tsv"

# An earlier filing answered here whose verdict never reached the merger's receipts keeps its file's turn: PRs 1 and 3
# (answered, no receipt in a non-empty snapshot) hold PR 4, a later copy of the same file. Unrelated PR 2 goes on.
printf '1\t%s\t%d\n3\t%s\t%d\n' "$(h 1)" $((now - 30000)) "$(h 3)" $((now - 30000)) > "$BC/done.tsv"
printf '9\t%s\n' "$(h 9)" > "$BC/reviewed.tsv"
[[ $(pick 0) == "2 $(h 2) m2" && $(pick 1) == "2 $(h 2) m2" && $(pick 2) == "2 $(h 2) m2" ]]
# PR 3 listed for a new check (recheck.tsv): it is checked in its place once PR 1 has its verdict, not before
printf '3\t%s\t%d\n' "$(h 3)" $((now - 30000)) > "$BC/recheck.tsv"
[[ $(pick 0) == "2 $(h 2) m2" ]]
printf '1\t%s\n' "$(h 1)" > "$BC/reviewed.tsv"
[[ $(pick 0) == "3 $(h 3) m3" ]]
rm "$BC/recheck.tsv"
# both verdicts given: PR 4 is next for its file
printf '1\t%s\n3\t%s\n' "$(h 1)" "$(h 3)" > "$BC/reviewed.tsv"
[[ $(pick 0) == "4 $(h 4) m4" && $(pick 2) == "2 $(h 2) m2" ]]
# no receipt snapshot (empty reviewed.tsv): nothing is held, as before
: > "$BC/reviewed.tsv"
[[ $(pick 0) == "4 $(h 4) m4" ]]
echo "batch pick: freshest, settled, oldest, pending-verdict and unreported-first-filing rules passed."
