#!/usr/bin/env bash
# No network or shared queue. Test the timing wrapper, including its failure path.
set -euo pipefail
writer=$(cd "$(dirname "$0")/.." && pwd)/tools/git_merge.sh
fixture=$(mktemp -d)
trap 'rm -rf -- "$fixture"' EXIT
cd "$fixture"
export GIT_ALLOW_PROTOCOL=file GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export GIT_AUTHOR_NAME=test GIT_AUTHOR_EMAIL=t@example.test GIT_COMMITTER_NAME=test GIT_COMMITTER_EMAIL=t@example.test
unset GIT_TRACE2_PERF GIT_TRACE2_PERF_BRIEF GIT_TRACE2_PARENT_SID
exec 3>&- 4>&-
source <(sed -n '/^writer_transport_group() (/,/^)/p' "$writer")
REQS=(a b c d)
ordinary_turn=1 complete_objects=0
writer_transport() { "$@"; }
git init -q --bare -b main origin
git init -q -b main base
git -C base remote add origin "file://$PWD/origin"
git -C base commit -qm first --allow-empty
git -C base push -q origin main
git -C base commit -qm second --allow-empty
tip=$(git -C base rev-parse HEAD)
out=$(writer_transport_group timeout 15 env LC_ALL=C git -C base -c push.negotiate=true \
  push -q origin "$tip:refs/heads/main" 2>metrics)
[[ -z $out && $(git -C origin rev-parse main) == "$tip" ]]
# Older Git releases only report some of the inner send-pack regions.
grep -Eq '^group push stages: requests=4 rc=0 git-ms=[0-9]+ refs-ms=([0-9]+|-) negotiate-ms=([0-9]+|-) pack-ms=([0-9]+|-) status-ms=([0-9]+|-) rounds=([0-9]+|-)$' metrics

# Model a nested HTTPS send-pack, then an interruption in negotiation.
writer_transport() {
  echo call >> calls
  [[ $GIT_TRACE2_PERF == 3 && $GIT_TRACE2_PERF_BRIEF == 1 ]] || return 88
  ! compgen -G 'gm-perf.*' >/dev/null || return 89
  cat >&3 <<'TRACE'
d0 | main | start | | 0.000123 | | | argv:private
d0 | main | region_enter | r1 | 0.100000 | | push | label:transport_push
d2 | main | region_enter | r1 | 0.200000 | | send_pack | ..label:push_negotiate
d3 | main | data | r1 | 0.230000 | 0.030000 | negotiate_us | ..total_rounds:2
d3 | main | data | r1 | 0.230000 | 0.030000 | negotiate_us | ..total_rounds:private
TRACE
  echo 'original error' >&2
  if [[ $1 == 124 ]]; then return 124; fi
  printf '%s\n' 'd2 | main | region_leave | r1 | 0.300000 | 0.100000 | send_pack | ..label:push_negotiate' >&3
  printf '%s\n' 'd0 | main | region_leave | r1 | 0.500000 | 0.400000 | push | label:transport_push' >&3
  if [[ $1 == 137 ]]; then
    echo 'd0 | main | region_leave | r1 | 0.600000 | private | push | label:transport_push' >&3
  fi
  return "$1"
}
for code in 1 124 137; do
  rc=0
  out=$(writer_transport_group "$code" 2>metrics) || rc=$?
  [[ $rc == "$code" && $out == 'original error' ]]
  case $code in
    1) [[ $(cat metrics) == 'group push stages: requests=4 rc=1 git-ms=400 refs-ms=- negotiate-ms=100 pack-ms=- status-ms=- rounds=2' ]] ;;
    124) [[ $(cat metrics) == 'group push stages: requests=4 rc=124 git-ms=open refs-ms=- negotiate-ms=open pack-ms=- status-ms=- rounds=2' ]] ;;
    137) [[ ! -s metrics ]] ;;
  esac
done
[[ $(wc -l < calls) -eq 3 ]]
if compgen -G 'gm-perf.*' >/dev/null; then exit 1; fi
( awk() { return 1; }
  rc=0
  out=$(writer_transport_group 124 2>metrics) || rc=$?
  [[ $rc == 124 && $out == 'original error' && ! -s metrics ]]
)

# Unavailable trace setup, occupied descriptors, or existing tracing go
# through the unmodified command exactly once.
writer_transport() {
  echo call >> calls
  [[ ${GIT_TRACE2_PERF-} != 3 && "$*" == 'unchanged arguments' ]] || return 88
  echo original >&2
  return 75
}
fallback() {
  local rc=0 out
  out=$(writer_transport_group unchanged arguments 2>metrics) || rc=$?
  [[ $rc == 75 && $out == original && ! -s metrics ]]
}
ordinary_turn=0 fallback
complete_objects=1 fallback
GIT_TRACE2_PERF=existing fallback
fallback 3>held
fallback 4>held
( REQS=(one); fallback )
( mktemp() { return 1; }; fallback )
( rm() { return 1; }; fallback )
for trace in gm-perf.*; do [[ ! -s $trace ]]; done
[[ $(wc -l < calls) -eq 12 ]]
echo 'group push stages passed'
