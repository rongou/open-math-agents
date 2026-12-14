#!/usr/bin/env bash
# File-only tests of the writer's actual helpers. Never run its queue entrypoint.
set -euo pipefail
writer=$(cd "$(dirname "$0")/.." && pwd)/tools/git_merge.sh
fixture=$(mktemp -d)
trap 'rm -rf -- "$fixture"' EXIT
export GIT_ALLOW_PROTOCOL=file GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export GIT_AUTHOR_NAME=test GIT_AUTHOR_EMAIL=t@example.test GIT_COMMITTER_NAME=test GIT_COMMITTER_EMAIL=t@example.test
cd "$fixture"
export GITHUB_WORKSPACE=$PWD
GITHUB_WORKSPACE=$(pwd -P)
Q=$GITHUB_WORKSPACE/spool
mkdir -p base/.github work_1 "$Q/req" "$Q/res"
control=$GITHUB_WORKSPACE/base/.github/merger-group-build
echo 'use 56 2099999999' > "$control"
cd work_1
git init -q -b main base
G='git -C base'
MYREPO=$($G rev-parse --absolute-git-dir)
source <(sed -n '
  /^group_builder_enabled() {/,/^}/p
  /^slot_pin_matches() {/,/^}/p
  /^fetch_slot_batch() (/,/^)/p
  /^confirm_paced_refs() {/,/^}/p
  /^read_group() {/,/^}/p
  /^prefetch_growth_slots() {/,/^}/p
  /^prefetch_paced_batch() {/,/^}/p' "$writer")

# The local origin advertises a changed head for request 2, even though its
# original commit is pinned and available in the private worker.
origin=$GITHUB_WORKSPACE/origin.git
git init --bare -q "$origin"
$G remote add origin "file://$origin"
for i in {1..9}; do
  src=$GITHUB_WORKSPACE/base_$i/.git
  git init --bare -q "$src"
  tree=$(git -C "$src" mktree </dev/null)
  heads[i]=$(git -C "$src" commit-tree "$tree" -m "trial $i")
  git -C "$src" update-ref "refs/oma/req/$i" "${heads[i]}"
  git -C "$origin" fetch -q "file://$src" "refs/oma/req/$i:refs/pull/$i/head"
  printf '%s\t%s\tfile\tadd\t%s\tnote\t%s\n' "$i" "${heads[i]}" "$$" "$src" > "$Q/req/$i"
done
git -C "$origin" update-ref refs/heads/main "${heads[1]}"
git -C "$origin" update-ref refs/pull/2/head "${heads[1]}"
MAXCHAIN=56 OMA_WRITER_SPACING=1 MERGER_EARLY_MIN_GROUP=36
filtered_group_enabled() { return 1; }
prepare_paced_prefix() { echo "${#REQS[@]}" >> prepared; }
fetch_paced_refs() { echo "${2:-paced} ${group_refs[*]}" >> fetched; }
timeout() { echo "$*" >> local_fetch; command timeout "$@"; }
wave() {
  local -a REQS=(1) group_refs=(refs/heads/main refs/pull/1/head)
  : > fetched; : > prepared; : > local_fetch
  prefetch_paced_batch "$(( $(date +%s) + $1 ))"
  [[ $(cat prepared) == $'1\n9' ]]
  [[ $(head -1 fetched) == 'paced refs/heads/main refs/pull/1/head' ]]
}
remote_growth() {
  wave "$1"
  [[ $(wc -l < fetched) -eq 2 ]]
  [[ $(tail -1 fetched) == "paced-growth $(echo refs/pull/{2..9}/head)" ]]
}
wave 60
[[ $(wc -l < fetched) -eq 1 && $(cat local_fetch) == *'fetch.unpackLimit=8'* ]]
for i in {2..9}; do $G --no-lazy-fetch cat-file -e "${heads[i]}^{commit}"; done
[[ ! -e $MYREPO/objects/info/alternates && -z $($G show-ref || :) ]]
[[ ! -e "$Q/res/2" && -e "$Q/req/2" ]]
python3() { return 1; }  # Require the real ls-remote fallback.
finish_group() { echo "$*" > deferred; }
read_group snapshot
confirm_paced_refs
[[ $MAIN == "${heads[1]}" && ${REQS[*]} == '1 3 4 5 6 7 8 9' && $(cat deferred) == 'DEFER 2' ]]
$G config pack.window 3
wave 60
[[ -s local_fetch && $(cat local_fetch) != *'fetch.unpackLimit'* ]]
$G config --unset pack.window
remote_growth 20
[[ ! -s local_fetch ]]
( timeout() { return 124; }; remote_growth 60 )
( OMA_WRITER_SPACING=0; remote_growth 60; [[ ! -s local_fetch ]] )
echo 'use 56 1000000000' > "$control"
remote_growth 60
[[ ! -s local_fetch ]]
echo 'use 56 2099999999' > "$control"
git -C "$GITHUB_WORKSPACE/base_9/.git" update-ref -d refs/oma/req/9
remote_growth 60
[[ ! -s local_fetch ]]

# Select push options without invoking the transport.
awk '/^        local -a pack_opts=/{copy=1} /^        if OUT=.*OMA_ORDINARY_GROUP_TURN=1 writer_transport/{exit} copy' "$writer" > options
nproc() { echo "${cpus:-4}"; }
options() {
  local -a REQS=() push_context=()
  local ordinary_turn=${ordinary:-1} complete_objects=${retry:-0} TIP i
  : > gm_results
  for (( i=1; i<=$1; i++ )); do
    REQS+=("r$i")
    printf -v TIP '%040x' "$i"
    printf 'r%s\tOK\t%s\n' "$i" "$TIP" >> gm_results
  done
  if [[ ${partial:-0} == 1 ]]; then echo partial >> gm_results; fi
  source ./options
  [[ ${pack_opts[*]} == "$2" ]]
}
options 10 ''
options 11 '-c pack.threads=1 -c pack.window=2'
options 17 '-c pack.threads=1 -c pack.window=2'
options 36 '-c pack.threads=1 -c pack.window=1'
cpus=2 options 36 ''
ordinary=0 options 36 ''
retry=1 options 36 ''
partial=1 options 36 ''
$G config pack.threads 3
options 36 ''
echo 'group transport passed'
