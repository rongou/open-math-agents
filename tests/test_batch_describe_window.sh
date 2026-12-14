#!/usr/bin/env bash
# describe_window (tools/batch_check.sh): at most BATCH_DESCRIBE_MAX rows a pass, oldest first, every row in turn.
set -eu -o pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
BC=$(mktemp -d); trap 'rm -rf "$BC"' EXIT
log() { :; }
eval "$(sed -n '/^describe_window() {/,/^}/p' "$root/tools/batch_check.sh")"
rows() { printf '%s\n' "1 h1 m1" "2 h2 m2" "3 h3 m3" "4 h4 m4" "5 h5 m5"; }
pass() { rows > "$BC/new.txt"; describe_window; awk '{printf "%s ", $1}' "$BC/new.txt"; }
export BATCH_DESCRIBE_MAX=2
more() { rows > "$BC/new.txt"; describe_window; echo "$DESCRIBE_MORE"; }
[[ $(pass) == "1 2 " ]]; [[ $(pass) == "3 4 " ]]; [[ $(pass) == "5 " ]]; [[ $(pass) == "1 2 " ]]
# the worker describes the next window at once while rows of this round remain (DESCRIBE_MORE)
rm "$BC/describe_tried.txt"; [[ $(more) == 1 ]]; [[ $(more) == 1 ]]; [[ $(more) == 0 ]]
grep -q 'if (( DESCRIBE_MORE )); then describe; continue; fi' "$root/tools/batch_check.sh"
# a new revision of a tried pull request is a new row
rm "$BC/describe_tried.txt"; pass >/dev/null
printf '%s\n' "1 h1b m1b" "2 h2 m2" "3 h3 m3" > "$BC/new.txt"; describe_window
[[ $(awk '{printf "%s ", $1 $3}' "$BC/new.txt") == "1m1b 3m3 " ]]
# within the limit, or 0: unchanged
BATCH_DESCRIBE_MAX=5 pass >/dev/null; [[ $(wc -l < "$BC/new.txt") == 5 ]]
BATCH_DESCRIBE_MAX=0 pass >/dev/null; [[ $(wc -l < "$BC/new.txt") == 5 ]]
# Production default: one pinned fetch per window and no gaps in the walk.
unset BATCH_DESCRIBE_MAX
rm -f "$BC/describe_tried.txt"
for expected in 400 400 3; do
  awk 'BEGIN{for(i=1;i<=803;i++) print i,"h" i,"m" i}' > "$BC/new.txt"
  describe_window
  [[ $(wc -l < "$BC/new.txt") == "$expected" ]]
  cut -d' ' -f1 "$BC/new.txt" >> "$BC/order"
done
cmp "$BC/order" <(seq 1 803)
[[ $DESCRIBE_MORE == 0 ]]
echo 'Verified the describe window: oldest first, every row in turn, new revisions, limit and switch.'
