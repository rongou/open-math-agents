#!/usr/bin/env bash
# No network. A positive read still only identifies the base for lint.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
source "$repo/tools/merger_step_read.sh"
export GITHUB_WORKSPACE=$(mktemp -d)
trap 'rm -rf -- "$GITHUB_WORKSPACE"' EXIT
cd "$GITHUB_WORKSPACE"
mkdir -p base/.github work_1
export ROOT=$PWD OMA_TOKEN_FILE=$PWD/token REPO=fixture/repo
printf 'test\n' > token
printf 'use 1 4102444800\n' > base/.github/merger-pr-reads
touch base/.github/merger-step-reads
now=$(date +%s)
step_read_budget "$now" 9900 10000 "$((now+3600))" 100
cd work_1
git init -q base
git -C base remote add origin "https://github.com/$REPO.git"
gh() {
  [[ $1 == api && $2 == graphql && "$*" == *'qualifiedName:"refs/heads/main"'* ]] || return 1
  echo call >> calls
  cat reply
  return "${RC:-0}"
}
export -f gh
head=abcdef1234567890abcdef1234567890abcdef12
jq -cn --arg oid "$head" '{data:{repository:{nameWithOwner:"fixture/repo",ref:{name:"main",prefix:"refs/heads/",target:{__typename:"Commit",oid:$oid}}}}}' > live
cp live reply
[[ $(verified_lint_main) == "$head"$'\t'refs/heads/main ]]
refuse() { if verified_lint_main >/dev/null 2>&1; then echo 'invalid response accepted'; exit 1; fi; }
for bad in '.errors=[{}]' '.data.repository.nameWithOwner="wrong/repo"' '.data.repository.ref.prefix="refs/tags/"' \
   '.data.repository.ref.name="main-old"' '.data.repository.ref.target.__typename="Tree"' \
   '.data.repository.ref.target.oid="missing"' '.data.repository.ref.target.oid=("0"*40)' '.data.repository.ref=null'; do
  jq "$bad" live > reply
  refuse
done
cat live live > reply
refuse
cp live reply
export RC=1
refuse
unset RC
: > calls
touch "$ROOT/budget_low"; refuse; rm "$ROOT/budget_low"
git -C base remote set-url origin https://github.com/wrong/repo; refuse
git -C base remote set-url origin "https://github.com/$REPO.git"
echo 'shadow 1 4102444800' > "$ROOT/base/.github/merger-pr-reads"; refuse
echo 'use 1 4102444800' > "$ROOT/base/.github/merger-pr-reads"
rm "$ROOT/step-read-until"; refuse
[[ ! -s calls ]]
echo 'verified lint ref fallback passed'
