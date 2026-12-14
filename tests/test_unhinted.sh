#!/usr/bin/env bash
# Offline. Exercise both production selectors with a synthetic acceptance
# lacking a problem ID and real Git hashes. No shared locks or live requests.
set -euo pipefail
repo=$(cd "${1:-$(dirname "$0")/..}" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
export ROOT=$PWD GITHUB_WORKSPACE=$PWD OMA_TOKEN_FILE=$PWD/token GH_HOST=github.com
export REPO=lefttosolve2/open-math-agents PR=7 HEAD_SHA=abcdef1234567890abcdef1234567890abcdef12
export GIT_ALLOW_PROTOCOL=file GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
unset GH_TOKEN GITHUB_TOKEN MERGER_REVIEW_PATCH
mkdir -p base/.github bin
printf '#!/bin/sh\nexit 95\n' > bin/gh
chmod +x bin/gh
export PATH="$ROOT/bin:$PATH"
echo token > token
echo 'use 54 4102444800' > base/.github/merger-pr-reads
touch base/.github/merger-step-reads
for i in 1 16 17; do
  git init -q "base_$i"
  git -C "base_$i" remote add origin "https://github.com/$REPO.git"
  mkdir -p "base_$i/tools" "work_$i/artifact"
  cp "$repo"/tools/{merger_pr_read.sh,merger_step_read.sh,review_patch.py} "base_$i/tools/"
  ln -s "$ROOT/base_$i" "work_$i/base"
  echo '{"verdict":"accepted","reason":""}' > "work_$i/artifact/verdict.json"
done
sed -n '/^projected_addition() {/,/^}/p' "$repo/tools/verdict_one.sh" > selector.sh
printf '%s\n' '-- λ' '' 'theorem t : True := trivial' > expected.lean
oid=$(git hash-object expected.lean)
jq -cn --arg repo "$REPO" --arg head "$HEAD_SHA" '
  {data:{repository:{nameWithOwner:$repo,pullRequest:{
    number:7,url:("https://github.com/"+$repo+"/pull/7"),headRefOid:$head,state:"OPEN",baseRefName:"main",
    isDraft:false,title:"New proof",body:"Credit fixture",createdAt:"2026-11-29T07:00:00Z",
    author:{__typename:"User",login:"fixture"},labels:{totalCount:0,nodes:[],pageInfo:{hasNextPage:false}},
    changedFiles:1,files:{totalCount:1,pageInfo:{hasNextPage:false},nodes:[
      {path:"proofs/New.lean",changeType:"ADDED",additions:3,deletions:0}]}
  }}}}' > first
jq -c --arg head "$HEAD_SHA" --arg oid "$oid" --rawfile text expected.lean '
  ($text | utf8bytelength) as $size |
  .data.repository.object={oid:$head,file:{path:"proofs/New.lean",type:"blob",mode:33188,oid:$oid,size:$size,
     object:{oid:$oid,byteSize:$size,isBinary:false,isTruncated:false,text:$text}}}' first > second

tick() { echo "$1" >> phases; }
gh() {
  local args="$*" query=""
  echo call >> calls
  [[ $1 == api && $2 == graphql && $GH_HOST == github.com && $args == *'owner=lefttosolve2'* &&
     $args == *'repo=open-math-agents'* && $args == *'number=7'* ]] || return 90
  for arg in "$@"; do
    if [[ $arg == query=* ]]; then query=${arg#query=}; fi
  done
  [[ $query == *pullRequest* && $query == *headRefOid* && $query != *mutation* ]] || return 91
  if [[ ${PWD##*/work_} != 17 ]]; then
    [[ $query == *changedFiles* && $query == *'files(first:2)'* && $query == *totalCount* &&
       $query == *hasNextPage* && $query == *changeType* && $query == *additions* && $query == *deletions* ]] || return 92
  fi
  if [[ $args == *'path='* ]]; then
    [[ $args == *'path=proofs/New.lean'* && $args == *"head=$HEAD_SHA"* &&
       $query == *'file(path:$path)'* && $query == *byteSize* && $query == *isBinary* &&
       $query == *isTruncated* && $query == *text* && $query != *'proofs/New.lean'* ]] || return 93
    [[ $CASE != revoke-during ]] || touch "$ROOT/budget_low"
    cat full
  else
    [[ $query != *'file(path:'* ]] || return 94
    cat metadata
  fi
}
export -f gh
check() (
  local slot=$1 expected=$3 reads=$4 outcome=miss
  export CASE=$2
  cd "$ROOT/work_$slot"
  source base/tools/merger_step_read.sh
  source base/tools/merger_pr_read.sh
  source "$ROOT/selector.sh"
  rm -f -- files.json projected-files.json "$ROOT/budget_low"
  : > calls; : > phases
  step_read_budget "$EPOCHSECONDS" 9900 10000 "$((EPOCHSECONDS+1800))" 100
  jq -c "${5:-.}" "$ROOT/first" > metadata
  jq -c "${6:-.}" "$ROOT/second" > full
  REVIEW_TREE=""
  HEAD_FETCH_FAILED=1
  read_current_review_pr
  grep -qx prquery phases
  [[ $(wc -l < calls) -eq 1 ]]
  case "$CASE" in
    no-failure) HEAD_FETCH_FAILED=0 ;;
    revoke-before) touch "$ROOT/budget_low" ;;
  esac
  if projected_addition; then outcome=hit; fi
  if [[ $outcome != "$expected" || $(wc -l < calls) -ne $reads ]]; then
    echo "$CASE in slot $slot got $outcome and $(wc -l < calls) calls, expected $expected with $reads" >&2
    exit 1
  fi
  if [[ $outcome == hit ]]; then
    jq -e '. == [{filename:"proofs/New.lean",status:"added"}]' files.json >/dev/null
    python3 -I base/tools/review_patch.py --projection "$REPO" "$PR" "$HEAD_SHA" proofs/New.lean \
      <<< "$REVIEW_TREE" > checked.lean
    cmp checked.lean "$ROOT/expected.lean"
  else
    [[ ! -e files.json ]]
  fi
)
check 1 valid hit 2
check 16 valid hit 2
check 17 outside miss 1
check 1 no-failure miss 1
check 1 revoke-before miss 1
check 1 revoke-during miss 2
for bad in '.changedFiles=2' '.files.totalCount=true' '.files.pageInfo.hasNextPage=true' '.files.nodes=[]' \
   '.files.nodes[0].changeType="MODIFIED"' '.files.nodes[0].path="proofs/../x.lean"' '.files.nodes[0].deletions=1'; do
  check 1 "first $bad" miss 1 ".data.repository.pullRequest |= ($bad)"
done
for bad in '.pullRequest.headRefOid=("d"*40)' '.pullRequest.isDraft=true' '.pullRequest.files.totalCount=2' \
   '.object.oid=("b"*40)' '.object.file.mode=40960' '.object.file.object.isTruncated=true' \
   '.object.file.object.text |= sub("λ";"π")'; do
  check 1 "second $bad" miss 2 . ".data.repository |= ($bad)"
done
echo 'ok: unhinted accepted additions, slot bounds, quota, exact checked bytes and negative paths'
