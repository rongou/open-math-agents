#!/usr/bin/env bash
# No network or shared locks. Stop the real writer just before taking the
# file lock. The ordinary group suite exercises the resulting .pool- rows.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
export GIT_ALLOW_PROTOCOL=file GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export REAL_GIT=$(command -v git) GITHUB_WORKSPACE=$PWD OMA_TOKEN_FILE=$PWD/token
export PR=7 REPO=fixture/repo FPATH=proofs/New.lean MODE=new
export OMA_WRITER_SPACING=1 OMA_WRITER_READY=yes OMA_ORDER_MODE=use
unset GH_HOST OMA_MERGE_ALONE
mkdir -p base/.github work_1 bin
echo fixture > token
touch base/.github/merger-step-reads
echo 'use 54 4102444800' > base/.github/merger-head-reads
echo 'use 54 4102444800' > base/.github/merger-pr-reads
echo 'use 16 4102444800' > base/.github/merger-group-fetch
echo 'use 1600000000' > base/.github/merger-writer-receipts
ROOT=$PWD
source "$repo/tools/merger_step_read.sh"
git init -q base_1
git -C base_1 remote add origin "https://github.com/$REPO.git"
mkdir -p base_1/tools base_1/proofs
cp "$repo"/tools/{merger_spacing.sh,merger_step_read.sh,verify_writer_head.py} base_1/tools/
echo proof > "base_1/$FPATH"
git -C base_1 add "$FPATH"
git -C base_1 -c user.name=test -c user.email=test@example.invalid commit -qm checked
export HEAD_SHA=$(git -C base_1 rev-parse HEAD)
blob=$(git -C base_1 rev-parse "HEAD:$FPATH")
cat > bin/curl <<'MOCK'
#!/bin/sh
request=$(cat)
case "$request" in *refs/pull/7/merge*) echo alternate >> events ;; esac
case "$CASE" in
  narrow-moved) printf '003e%040d refs/pull/7/head\n0000\n200 application/x-git-upload-pack-result' 5 ;;
  narrow-refused) printf '\n429 text/plain'; exit 22 ;;
  *) printf '\n000 '; exit 28 ;;
esac
MOCK
cat > bin/git <<'MOCK'
#!/bin/sh
case "$3" in
  ls-remote)
    echo git >> events
    case "$CASE" in
      quick) printf '%s\trefs/pull/7/head\n' "$HEAD_SHA"; exit 0 ;;
      refused) echo 'HTTP 429' >&2; exit 128 ;;
      partial) printf 'partial'; sleep .4; exit 124 ;;
      late-empty) sleep .5; exit 0 ;;
      late-error) sleep .5; exit 128 ;;
      late-moved) sleep .5; printf '%040d\trefs/pull/7/head\n' 5; exit 0 ;;
      late-refused) sleep .5; echo gitmon >&2; exit 124 ;;
      late-match) sleep .5; printf '%s\trefs/pull/7/head\n' "$HEAD_SHA"; exit 0 ;;
      narrow-moved|narrow-refused|outside|draft|solo|filtered|shadow|budget) exit 124 ;;
      *) sleep .5; exit 124 ;;
    esac ;;
  --no-lazy-fetch) [ "$CASE" != without-object ] || exit 1; exec "$REAL_GIT" "$@" ;;
  fetch|push) echo unexpected >> events; exit 1 ;;
  *) exec "$REAL_GIT" "$@" ;;
esac
MOCK
chmod +x bin/git bin/curl
export PATH="$ROOT/bin:$PATH"
gh() {
  [[ $1 == api && $2 == graphql && $GH_HOST == github.com && "$*" == *"number=$PR"* ]] || return 1
  echo api >> events
  case "$CASE" in
    no-answer) return 1 ;;
    api-revoked) echo 'shadow 54 4102444800' > "$GITHUB_WORKSPACE/base/.github/merger-head-reads"; cat reply ;;
    api-moved) jq '.data.repository.pullRequest.headRefOid="moved"' reply ;;
    api-draft) jq '.data.repository.pullRequest.isDraft=true' reply ;;
    *) cat reply ;;
  esac
}
export -f gh
cd work_1
ln -s "$ROOT/base_1" base
cp "base/$FPATH" checked.lean
jq -cn --arg head "$HEAD_SHA" '{data:{repository:{nameWithOwner:"fixture/repo",pullRequest:{
  number:7,state:"OPEN",baseRefName:"main",headRefOid:$head,isDraft:false,url:"https://github.com/fixture/repo/pull/7",
  headRefName:"submission",headRef:{name:"submission",target:{__typename:"Commit",oid:$head}}}}}}' > reply
# Scale only the overlap point in this fixture. Keep both production timeouts.
sed -e '/^# The title goes/,$d' -e 's/-n 1 -t 22 /-n 1 -t 0.1 /' "$repo/tools/git_merge.sh" > writer.sh
echo 'printf "%s\n" "${pooled_blob:-ordinary}"' >> writer.sh
run() {
  export CASE=$1
  local rc=0 now=${EPOCHSECONDS:-$(date +%s)}
  step_read_budget "$now" 9900 10000 "$((now+3600))" 100
  : > events
  bash writer.sh > result 2> diagnostic || rc=$?
  [[ ! -e gm_head.out && ! -e gm_head.err ]]
  [[ $rc == "$2" && $(paste -sd, events) == "$3" && $(cat result) == "${4:-}" ]] || {
    echo "$CASE failed rc=$rc" >&2; cat events result diagnostic >&2; exit 1; }
}
run quick 0 git ordinary
run exact 0 git,api "$blob"
run without-object 0 git,api "$blob"
run late-match 0 git,api ordinary
run late-empty 1 git,api,alternate
for case_name in late-moved late-refused late-error; do run "$case_name" 1 git,api; done
for case_name in no-answer api-moved api-draft; do run "$case_name" 3 git,api; done
run api-revoked 3 git,api
echo 'use 54 4102444800' > "$ROOT/base/.github/merger-head-reads"
for case_name in narrow-moved narrow-refused refused partial; do run "$case_name" 1 git; done
OMA_WRITER_READY=no run draft 1 git
OMA_MERGE_ALONE=1 run solo 1 git
touch "$ROOT/base/.github/merger-filtered-groups"
run filtered 1 git
rm "$ROOT/base/.github/merger-filtered-groups"
echo 'shadow 54 4102444800' > "$ROOT/base/.github/merger-head-reads"
run shadow 1 git
echo 'use 54 4102444800' > "$ROOT/base/.github/merger-head-reads"
touch "$ROOT/budget_low"; run budget 1 git; rm "$ROOT/budget_low"
cd "$ROOT"
mv work_1 work_17
cd work_17
run outside 1 git
[[ $(grep -c 'API confirmed after Git timeouts' "$ROOT/merger_out.txt") == 2 ]]
echo 'ok: silence-only positive group recovery, conflicting Git, budget and fallback'
