#!/usr/bin/env bash
# Run only the local admission checks, with a stub for every quota and clock read.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
src=$repo/tools/merger_loop.sh
ROOT=$(mktemp -d)
trap 'rm -rf -- "$ROOT"' EXIT
cd "$ROOT"
source "$repo/tools/merger_workers.sh"
source "$repo/tools/merger_backoff.sh"
sed -n '/^backlog_due() {/,/^}/p; /^backlog_ready() {/,/^}/p' "$src" > backlog.sh
source ./backlog.sh
grep -q '^    if backlog_ready; then' "$src"
remaining() {
  echo read >> quota
  case $change in
    claim) touch writer-has-claims ;;
    block) touch writer-block-main ;;
    enqueue) echo row > queue.tsv ;;
  esac
  printf '%s\n' "$reply"
}
check_backlog() { # expected readiness, number of reads
  local ok=0
  : > quota
  if backlog_ready; then ok=1; fi
  [[ $ok == "$1" ]] && (( $(wc -l < quota) == $2 )) || {
    echo "backlog at $NOW: expected $1/$2, got $ok/$(wc -l < quota)" >&2; exit 1
  }
}
BPID=""; LAST_BACKLOG=10000; LAST_BACKLOG_COPY=10000; reply='1501 0'; change=
NOW=10899; check_backlog 0 0
NOW=10900; check_backlog 1 1
echo row > queue.tsv
NOW=13599; check_backlog 0 0
NOW=13600; check_backlog 1 1
BPID=$$; check_backlog 0 0; BPID=""
LAST_BACKLOG_COPY=13541; check_backlog 0 0
LAST_BACKLOG_COPY=13540; check_backlog 1 1
for reply in '' 'error' '999 0' '1500 0'; do check_backlog 0 1; done
reply='1501 0'
: > queue.tsv
NOW=14000; LAST_BACKLOG=13000
for change in claim block enqueue; do
  check_backlog 0 1  # state changed while reading the quota
  check_backlog 0 0  # next tick sees the blocker before any request
  rm -f writer-has-claims writer-block-main queue.tsv
done
change=; check_backlog 1 1

# Extract the gate after slot cleanup, up to the first possible checkout.
awk '/^    unset "SLOT_HEADS/ {emit=1;next} /^    ready_review_slot / {exit} emit' "$src" > gate.sh
grep -q MERGER_ADMIT_STOP_BEFORE_END gate.sh
date() { echo read >> clock; echo "$stamp"; }
check_slot() { # expected eligible slots and clock reads
  local i n=0
  : > clock
  for i in 1 2 3; do
    source ./gate.sh
    n=$(( n + 1 ))
  done
  [[ $n == "$1" ]] && (( $(wc -l < clock) == $2 )) || {
    echo "slot: expected $1/$2, got $n/$(wc -l < clock)" >&2; exit 1
  }
}
SLOTS=3; TARGET_SLOTS=3; LIVE_SLOT_LIMIT=3; RUNNING_REVIEWS=0; QI=0; QL=()
GH_BACKOFF_CAP=0; GH_BACKOFF_UNTIL=0; ORDER_ADMIT_AFTER=0
NOW=10000; END=11000; MERGER_ADMIT_STOP_BEFORE_END=180; stamp=10819
check_slot 0 0
QL=(row); ORDER_ADMIT_AFTER=10001; check_slot 0 0; ORDER_ADMIT_AFTER=10000
touch budget_low; check_slot 0 0; rm budget_low
GH_BACKOFF_UNTIL=10001; check_slot 0 0; GH_BACKOFF_UNTIL=10000
GH_BACKOFF_CAP=1; RUNNING_REVIEWS=1; check_slot 0 0; RUNNING_REVIEWS=0
LIVE_SLOT_LIMIT=2; check_slot 2 2
stamp=10820; check_slot 0 2

# Explicit modes never need to parse the update time. Normal rows still do.
sed -n '/^    OLD=0/,/^    SLOT_ROW\[/ { /^    SLOT_ROW\[/!p; }' "$src" > age.sh
START=10000; UPD=example; stamp=9999; : > clock
for MODE in batch remerge; do OLD=1; source ./age.sh; [[ $OLD == 0 && ! -s clock ]]; done
MODE=''; source ./age.sh; [[ $OLD == 1 && -s clock ]]
stamp=10000; source ./age.sh; [[ $OLD == 0 ]]
echo 'ok: backlog eligibility, admission deadlines and run age'
