#!/usr/bin/env bash
# Replay the final ordinary-group probe against an isolated Git v2 server.
# No GitHub network, writer locks, workflow credentials or live spool.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
export GIT_ALLOW_PROTOCOL=file GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export GIT_AUTHOR_NAME=fixture GIT_AUTHOR_EMAIL=test@example.test GIT_COMMITTER_NAME=fixture GIT_COMMITTER_EMAIL=test@example.test
export GITHUB_WORKSPACE=$PWD REPO=fixture/remote SERVER=$PWD/server.git
mkdir -p base/.github bin req work_1
echo 'use 47 4102444800' > base/.github/merger-group-build
git init -q --bare "$SERVER"
tree=$(git --git-dir="$SERVER" mktree </dev/null)
main=$(git --git-dir="$SERVER" commit-tree "$tree" -m main)
git --git-dir="$SERVER" update-ref refs/heads/main "$main"
Q=$PWD
cd work_1
git init -q base
git -C base remote add origin "https://github.com/$REPO.git"
mkdir base/tools
cp "$repo/tools/verify_writer_head.py" base/tools
source <(sed -n '/^log_prefix_probe() {/,/^}/p; /^group_builder_enabled() {/,/^}/p; /^confirm_oldest_paced_refs() {/,/^}/p' "$repo/tools/git_merge.sh")
cat > "$Q/bin/curl" <<'STUB'
#!/usr/bin/env bash
set -euo pipefail
[[ "$*" == *"--max-time 8 "* && "$*" == *'https://github.com/fixture/remote.git/git-upload-pack'* ]]
cat > request
grep -ao 'ref-prefix ' request | wc -l >> calls
case $CASE in
  timeout) exit 28 ;;
  limited) printf '\n429 text/plain'; exit 22 ;;
  malformed) printf '0005x0000\n200 application/x-git-upload-pack-result'; exit 0 ;;
esac
GIT_PROTOCOL=version=2 git upload-pack --stateless-rpc "$SERVER" < request
printf '\n200 application/x-git-upload-pack-result'
STUB
chmod +x "$Q/bin/curl"
export PATH="$Q/bin:$PATH" OMA_WRITER_SPACING=1
for i in {1..48}; do
  heads[i]=$(git --git-dir="$SERVER" commit-tree "$tree" -p "$main" -m "proof $i")
  git --git-dir="$SERVER" update-ref "refs/pull/$i/head" "${heads[i]}"
  printf '%s\t%s\tproofs/p%s.lean\tnew\t%s\tnote\t-\n' "$i" "${heads[i]}" "$i" "$$" > "$Q/req/$i"
done
ordinary_group_clock_enabled() { [[ ${OMA_ORDINARY_GROUP_TURN:-} == 1 ]]; }
retry_shared_group() {
  [[ $1 == full-refs-unavailable && ${#REQS[@]} -gt 0 ]] || exit 1
  echo "${REQS[*]}" >> retained
}
check() (
  local total=$1 accepted=$2 queried=$3 i rc=0
  export CASE=$4
  : > calls; : > retained; : > "$Q/merger_out.txt"
  ordinary_turn=1 prefix_tried=0 MAIN= transfer_note=
  alt_prs=(); REQS=(); group_refs=(refs/heads/main)
  for ((i=1;i<=total;i++)); do REQS+=("$i"); group_refs+=("refs/pull/$i/head"); done
  case $CASE in
    alt) alt_prs=(4) ;;
    handoff) ordinary_turn=0 ;;
    remapped) group_refs[12]=refs/pull/13/head ;;
    budget) touch "$Q/budget_low" ;;
    blocked) touch "$Q/writer-block-main" ;;
    again) prefix_tried=1 ;;
  esac
  original=("${REQS[@]}")
  confirm_oldest_paced_refs || rc=$?
  rm -f "$Q/budget_low" "$Q/writer-block-main"
  if (( queried )); then
    [[ $(wc -l < calls) -eq 1 && $(cat calls) -eq $((queried+1)) ]]
  else
    [[ ! -s calls ]]
  fi
  if (( queried >= 17 )); then
    status=answered
    case $CASE in timeout|limited|malformed|absent) status=unavailable ;; esac
    grep -q "group recovery: requests=$total matched=$accepted result=$status$" "$Q/merger_out.txt"
  else
    [[ ! -s $Q/merger_out.txt ]]
  fi
  if (( accepted )); then
    [[ $rc == 0 && $MAIN == "$main" && ${REQS[*]} == "${original[*]:0:accepted}" &&
       $transfer_note == " verified-prefix=$accepted/$total" ]]
    [[ $(cat retained) == "${original[*]:accepted}" ]]
    if confirm_oldest_paced_refs; then exit 1; fi
    [[ $(wc -l < calls) -eq 1 ]]
  else
    [[ $rc == 1 && -z $MAIN && ! -s retained && ${REQS[*]} == "${original[*]}" ]]
  fi
)
check 6 3 3 small
check 16 8 8 small
check 17 17 17 first
check 29 29 29 observed
check 46 46 46 peak
check 47 47 47 boundary
check 48 8 8 outside
check 29 8 8 budget
check 29 8 8 blocked
for mode in alt handoff again; do check 29 0 0 "$mode"; done
for mode in limited timeout malformed; do check 29 0 29 "$mode"; done
check 29 11 29 remapped
git --git-dir="$SERVER" update-ref refs/pull/24/head "$main"
check 46 23 46 moved
git --git-dir="$SERVER" update-ref refs/pull/24/head "${heads[24]}"
git --git-dir="$SERVER" update-ref refs/pull/46/head "$main"
check 46 45 46 changed_last
git --git-dir="$SERVER" update-ref refs/pull/46/head "${heads[46]}"
git --git-dir="$SERVER" update-ref refs/pull/8/head "$main"
check 46 0 46 insufficient
git --git-dir="$SERVER" update-ref refs/pull/8/head "${heads[8]}"
git --git-dir="$SERVER" update-ref -d refs/pull/9/head
check 46 8 46 missing
git --git-dir="$SERVER" update-ref -d refs/pull/5/head
check 46 0 46 oldest
git --git-dir="$SERVER" update-ref -d refs/heads/main
check 29 0 29 absent
echo 'ok: bounded oldest-prefix recovery, 22 cases, exact live Git v2 refs and ordered suffix'
