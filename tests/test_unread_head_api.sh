#!/usr/bin/env bash
# An unavailable pull-ref advertisement may only use the exact live PR and ref.
# No Git remotes are contacted. Run the real budget, origin and response checks.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
source "$repo/tools/merger_step_read.sh"
root=$(mktemp -d)
trap 'rm -rf -- "$root"' EXIT
cd "$root"
export GITHUB_WORKSPACE=$PWD ROOT=$PWD OMA_TOKEN_FILE=$PWD/token REPO=fixture/repo PR=42
export HEAD_SHA=abcdef1234567890abcdef1234567890abcdef12 GIT_ALLOW_PROTOCOL=file
unset GH_HOST
mkdir -p base/.github bin
printf '#!/bin/sh\nexit 96\n' > bin/gh; chmod +x bin/gh
export PATH="$ROOT/bin:$PATH"
echo token > token
policy=$ROOT/base/.github/merger-pr-reads
echo 'use 54 4102444800' > "$policy"
touch base/.github/merger-step-reads
grant() {
  local now=${EPOCHSECONDS:-$(date +%s)}
  step_read_budget "$now" 9900 10000 "$((now + 3600))" 100
}
grant
for i in 1 16 17; do
  git init -q "base_$i"
  git -C "base_$i" remote add origin "https://github.com/$REPO.git"
  mkdir "work_$i"; ln -s "$ROOT/base_$i" "work_$i/base"
done
gh() {
  echo call >> "$ROOT/calls"
  [[ $1 == api && $2 == graphql && $GH_HOST == github.com && "$*" == *'owner=fixture'* &&
     "$*" == *'repo=repo'* && "$*" == *'number=42'* && "$*" == *pullRequest* && "$*" == *headRefOid* &&
     "$*" == *headRefName* && "$*" == *target* && "$*" == *'__typename'* ]] || return 1
  if [[ ${MOCK_PAUSE:-0} == 1 ]]; then touch "$ROOT/budget_low"; fi
  cat "$ROOT/reply"
  return "${MOCK_RC:-0}"
}
export -f gh
jq -cn --arg oid "$HEAD_SHA" '{data:{repository:{nameWithOwner:"fixture/repo",pullRequest:{
  number:42, state:"OPEN", baseRefName:"main", headRefOid:$oid, isDraft:false,
  url:"https://github.com/fixture/repo/pull/42", headRefName:"topic/42",
  headRef:{name:"topic/42",target:{__typename:"Commit",oid:$oid}}
}}}}' > live
cp live reply
check() { # expected status (ok/deny), number of API requests, case
  local outcome=deny
  : > "$ROOT/calls"
  if verified_unread_head > "$ROOT/result" 2> "$ROOT/err"; then outcome=ok; fi
  if [[ $outcome != "$1" || -s "$ROOT/result" ]] || (( $(wc -l < "$ROOT/calls") != $2 )); then
    echo "unexpected result for $3 (got $outcome, expected $1 with $2 calls)" >&2
    cat "$ROOT/err" >&2
    exit 1
  fi
}
cd "$ROOT/work_1"
check ok 1 'first slot'
cd "$ROOT/work_16"
check ok 1 'last eligible slot'
cd "$ROOT/work_17"
check deny 0 'slot outside trial despite wider read policy'
cd "$ROOT/work_1"
for bad in '.errors=[{}]' '.errors=null' '.data.repository.nameWithOwner="wrong/repo"' 'del(.data.repository.nameWithOwner)'; do
  jq "$bad" "$ROOT/live" > "$ROOT/reply"
  check deny 1 "$bad"
done
for bad in '.=null' '.number=43' '.number="42"' '.state="CLOSED"' '.baseRefName="main-old"' '.isDraft=true' \
   '.headRefOid=("a"*40)' '.url="https://github.com/fixture/repo/pull/420"' '.headRef.name="other"' '(.headRef.name,.headRefName)=""' \
   '.headRef.target.__typename="Tree"' '.headRef.target.oid=("b"*40)' '.headRef=null'; do
  jq ".data.repository.pullRequest |= ($bad)" "$ROOT/live" > "$ROOT/reply"
  check deny 1 "$bad"
done
for field in number state baseRefName headRefOid isDraft url headRefName headRef.name headRef.target.__typename headRef.target.oid; do
  jq "del(.data.repository.pullRequest.$field)" "$ROOT/live" > "$ROOT/reply"
  check deny 1 "missing $field"
done
cat "$ROOT/live" "$ROOT/live" > "$ROOT/reply"; check deny 1 'two responses'
echo '{' > "$ROOT/reply"; check deny 1 'truncated response'
cp "$ROOT/live" "$ROOT/reply"
export MOCK_RC=1; check deny 1 'failed command with valid stdout'; unset MOCK_RC
grant
export MOCK_PAUSE=1; check deny 1 'grant revoked during read'; unset MOCK_PAUSE
check deny 0 'low budget'; rm "$ROOT/budget_low"
GH_HOST=example.org check deny 0 'untrusted API host'
PR=0 check deny 0 'invalid PR number'
HEAD_SHA=0000000000000000000000000000000000000000 check deny 0 'zero object id'
HEAD_SHA=bad check deny 0 'malformed head'
git -C base remote set-url origin https://github.com/wrong/repo; check deny 0 'origin mismatch'
git -C base remote set-url origin "https://github.com/$REPO"
check ok 1 'canonical origin without suffix'
echo 'shadow 54 4102444800' > "$policy"; check deny 0 'shadow policy'
echo 'use 54 1000000000' > "$policy"; check deny 0 'expired policy'
echo 'use 54 4102444800' > "$policy"
mv "$ROOT/token" "$ROOT/old-token"; echo replacement > "$ROOT/token"; check deny 0 'rotated token'
grant
rm "$ROOT/step-read-until"; check deny 0 'missing grant'
echo 'ok: unread head requires exact live PR, commit ref, origin, slot and budget'
