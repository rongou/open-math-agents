#!/usr/bin/env bash
# tools/batch_lib.sh land_yield_capped / land_yield_stamp: a batch landing's own cap on its waits for the merger's turn
# (BATCH_LAND_YIELD_CAP, 600 s from its FIRST real wait; 0: none of its own). 12 Dec: merger_yield_for counted its 600 s
# from each newest merger group, so a landing that missed the 45 s opening waited until the 90-wait cap (~35 min).
# Also: tools/batch_pr.sh asks the cap at both of its landings (the group's and one batch's), at both checks each.
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
FAILS=0; fail() { echo "FAIL: $*" >&2; FAILS=$(( FAILS + 1 )); }
source "$here/tools/batch_lib.sh" 2>/dev/null || { echo "cannot source batch_lib.sh" >&2; exit 2; }
declare -F land_yield_capped > /dev/null && declare -F land_yield_stamp > /dev/null || { echo "functions missing" >&2; exit 2; }
# no wait yet: never capped, however long the landing has run
land_yield_t0=0; BATCH_LAND_YIELD_CAP=2 land_yield_capped || fail "no wait yet, yet capped"
[[ $land_yield_t0 == 0 ]] || fail "land_yield_capped stamped the start"
# the first real wait stamps the start; a later one keeps it
land_yield_stamp; t=$land_yield_t0; (( t > 0 )) || fail "land_yield_stamp did not stamp"
BATCH_LAND_YIELD_CAP=2 land_yield_capped || fail "capped right after its first wait"
land_yield_t0=$(( t - 1 )); t=$land_yield_t0; land_yield_stamp; [[ $land_yield_t0 == "$t" ]] || fail "a later wait moved the start"
# past the cap: capped; 0: no cap of its own; junk: the default 600
land_yield_t0=$(( $(date +%s) - 5 )); BATCH_LAND_YIELD_CAP=2 land_yield_capped && fail "not capped 5 s after its first wait (cap 2)"
BATCH_LAND_YIELD_CAP=0 land_yield_capped || fail "BATCH_LAND_YIELD_CAP=0 capped"
BATCH_LAND_YIELD_CAP=x land_yield_capped || fail "junk cap: not the default 600"
land_yield_t0=$(( $(date +%s) - 700 )); unset BATCH_LAND_YIELD_CAP; land_yield_capped && fail "default 600 not applied after 700 s"
# tools/batch_pr.sh: every wait for the merger's turn and every opening check before a push ask the cap and stamp
bp="$here/tools/batch_pr.sh"
n=$(grep -cE 'yield_waits:-0\} < 90 \)\) && land_yield_capped' "$bp"); (( n == 4 )) || fail "batch_pr.sh: $n of 4 merger-turn checks capped"
n=$(grep -c 'land_yield_stamp' "$bp"); (( n == 4 )) || fail "batch_pr.sh: $n of 4 waits stamp the start"
n=$(grep -c 'land_yield_t0=0' "$bp"); (( n == 2 )) || fail "batch_pr.sh: $n of 2 landings start their own cap"
grep -q "BATCH_LAND_YIELD_CAP: \${{ vars.BATCH_LAND_YIELD_CAP || '600' }}" "$here/.github/workflows/batch-pr.yml" || fail "batch-pr.yml: the variable is not passed"
for v in "BATCH_GROUP_MAX: \${{ vars.BATCH_GROUP_MAX || '8' }}" "BATCH_GROUP_WAIT: \${{ vars.BATCH_GROUP_WAIT || '300' }}"; do
  grep -qF "$v" "$here/.github/workflows/batch-pr.yml" || fail "batch-pr.yml: not passed: $v"
done
# a junk cap falls back to 600, not to 0 (no cap): 5 s after the first wait it is not capped, 700 s after it is
land_yield_t0=$(( $(date +%s) - 700 )); BATCH_LAND_YIELD_CAP=x land_yield_capped && fail "junk cap: not the default 600 (700 s)"
if (( FAILS == 0 )); then echo "batch land yield: all checks passed"; else echo "batch land yield: $FAILS FAILED"; exit 1; fi
