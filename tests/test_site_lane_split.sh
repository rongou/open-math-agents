#!/usr/bin/env bash
# The site lane split (tools/site_split.sh; batch-pr.yml's site_claim, site_renew, site_land and site_final jobs and
# rented-lane.yml's work job) against a local origin, the mock site (tests/mock_site.py), the mock checking server
# (tests/mock_leanfast.py) and a stub gh (GitHub's API: the work run, its artifact, the jobs of the claim's run). Each
# job runs as tools/site_batch.sh with SITE_SPLIT set, in a checkout and work directory of its own (the land job never
# sees the rented runner's objects; it fetches result.json from the stub API, zipped as GitHub serves an artifact).
# The cases:
#   1. a claim end to end: the rules decided by the claim job (its outputs: the digest, the claim id, its receipts), the
#      checks by the work job (no call to the site, no push, no token, its own key; result.json batch ids only), the
#      work run found by the land job through the API, every outcome decided by it from the server's results it reads
#      with its own key (the read grant), the landing commit built by it from the claim's bytes (its diff exactly the
#      gated files), every receipt reported once; a same-claim proof goes back keeping its place
#   2. the land job run again: nothing reported or landed twice; a receipt the claim no longer holds: not landed,
#      reported or credited (2c: also one the claim job found landed earlier)
#   3-4. content_sha256 missing, wrong, or the job's and its result's not the same: nothing lands, back keeping the
#      place; either one alone, right: lands
#   5. forged result.json: fake verdicts and other fields beside the batch ids, other bytes, other receipts' batches,
#      wrong batch ids, over 256 KiB, another schema, another claim's, a link; the server's real verdict for the
#      claim's bytes checked against another commit or unpinned, a replacing or same-claim proof, a rejection against
#      another statement, an accept whose log mentions sorry: each decided by the land job's rules alone
#   5n. no read grant: the land job cannot read the rented key's batches: everything back keeping its place
#   5o. the server's deferrals mapped by the land job (slow, runnerFault, slowPassed, the box's doing, needs hosted)
#   5p. the work job's batches: 40 files at most, sized by its key's room; a 429 waited out
#   5q. the batches the land job takes: 45 files in one, a receipt twice ("first of several"), a job that is not this
#       claim's, a try timeout under the lane's: none of their jobs used
#   6. the work run failed or was cancelled: everything back keeping its place (needsLocal kept), and a rerun reports
#      nothing twice
#   7. claim.json changed after the claim job: the work job stops; the land job gives the claim back from the claim
#      job's outputs, lands nothing
#   8. a name the split never lands: back for a hosted runner, and the claim finished by the claim job (no work run)
#   9. the claim job failing after its claim: its files back once, keeping their place
#   10. the renew job: by the claim id of the claim job's outputs, until site-land has ended or the claim holds nothing
#   11. split_diff_ok: the landing commit's diff, checked before the push
#   12. batch-pr.yml and rented-lane.yml: the switch, each job's permissions, runner and secrets (the work job its own
#       key only, in a workflow of its own on rented-lane, no cache), what the land job downloads, that it runs nothing
#       of it (main's tools, checked out by it), every action pinned
#   12b. the land job's tools: the downloads only ever jq's, stat's, unzip's or sha256sum's input; nothing evaluated or
#       sourced
#   13. the week rule: what the rented runner could cause (an old oma_commit, a cancel, a result with no verdict) is
#       never a rejection, a runnerFault or a slow flag, even for a receipt claimed over a week ago; after 3 earlier
#       claims, back for a hosted runner
#   14. the work run through the API: none, two, one on another branch or of another event, one still running at its
#       time (cancelled): not used; the artifact: none, two, two members, a link, too big: not read
#   15. the land job's own budget (SITE_SPLIT_LAND_MIN before SITE_DEADLINE) and the checking server unset: every file
#       back keeping its place, never exit 9
#   16. a land job that pushed and could not report: its rerun reports the landing and credits it
#   17. release (site_final): the claim given back from the claim job's outputs alone, its stored needsLocal kept; idempotent
#   18. mutation checks: each guard broken in a copy of the tools makes its case fail
# Run: bash tests/test_site_lane_split.sh
set -uo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d)
export MOCK_SITE="$fx/site" MOCK_LF="$fx/lf" MOCK_LF_SECRET=00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff
# the hosted jobs' key (lts-1) and the rented runner's (lts-sitelane-1), each its own secret (the mock: MOCK_LF_KEYS)
LTS1=$(printf '1%.0s' $(seq 64)); SLKEY=$(printf '2%.0s' $(seq 64))
export MOCK_LF_KEYS="{\"lts-1\": \"$LTS1\", \"lts-sitelane-1\": \"$SLKEY\"}"
mkdir -p "$MOCK_SITE" "$MOCK_LF"
# (the mocks on free ports of the system's choosing: MOCK_PORT_FILE)
MOCK_PORT_FILE="$fx/port.site" python3 -I "$here/tests/mock_site.py" 0 & MOCK=$!
MOCK_PORT_FILE="$fx/port.lf" python3 -I "$here/tests/mock_leanfast.py" 0 & MOCKLF=$!
trap 'kill $MOCK $MOCKLF 2>/dev/null; rm -rf "$fx"' EXIT
for _ in $(seq 1 100); do [[ -s $fx/port.site && -s $fx/port.lf ]] && break; sleep 0.1; done
PORT=$(cat "$fx/port.site"); LPORT=$(cat "$fx/port.lf")
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export REPO=o/r OMA_SITE="http://127.0.0.1:$PORT" SITE_OIDC=test-oidc NO_PROXY=127.0.0.1,localhost no_proxy=127.0.0.1,localhost
export BATCH_LIST_GAP=0 BATCH_LIST_RETRY_SLEEP=0 SITE_LIST_RETRY_SECONDS=0 SITE_MAIN_SYNC=0
export LEANFAST_URL="http://127.0.0.1:$LPORT" LEANFAST_KEY_ID=lts-1 LEANFAST_SECRET=$LTS1 SITE_REMOTE_WAVES=1
export SITE_SPLIT_MAIN_URL="file://$fx/origin.git"   # (site_final's look at main since the claim: the local origin, never the network)
unset OMA_NO_LOCAL_CHECKS SITE_NO_LOCAL_LEAN SITE_SPLIT
for _ in $(seq 1 30); do curl -s -o /dev/null "$OMA_SITE/api/queue" && curl -s -o /dev/null "$LEANFAST_URL/v1/health" && break; sleep 0.2; done

mkdir -p "$fx/bin"
# gh (GitHub's API, as the land and renew jobs call it): an empty search (no open batch); the claim's run 77, its jobs
# (site-land and site-final as $fx/jobstate says, "<site-land status> [<site-final status>]", site-final unlisted without one: case 10); the runs of rented-lane.yml ($fx/runs.json), the artifacts of a run
# ($fx/arts.json) and an artifact's zip ($fx/art.zip); a run's cancel, recorded ($fx/cancels)
cat > "$fx/bin/gh" <<EOF
#!/usr/bin/env bash
[[ -e "$fx/ghfail" ]] && exit 1
echo "\$*" >> "$fx/gh.log"
if [[ " \$* " == *" search/issues "* ]]; then jq -r "\${!#}" <<< '{"total_count": 0, "incomplete_results": false, "items": []}'; exit \$?; fi
case "\$*" in
  "api repos/o/r/actions/runs/77/jobs?per_page=100")
    read -r ls fs < "$fx/jobstate" 2>/dev/null || { ls=in_progress; fs=; }
    jq -n --arg s "\$ls" --arg f "\$fs" '{jobs: ([{name: "site-claim", status: "completed"}, {name: "site-land", status: \$s}] + (if \$f == "" then [] else [{name: "site-final", status: \$f}] end))}'; exit ;;
  "api repos/o/r/actions/workflows/rented-lane.yml/runs?event=workflow_dispatch&branch=rented-lane&created=%3E%3D"*"&per_page=100")
    [[ -s "$fx/runs.json" ]] || exit 1; cat "$fx/runs.json"; exit ;;
  "api repos/o/r/actions/runs/"[0-9]*"/artifacts?per_page=100") [[ -s "$fx/arts.json" ]] || exit 1; cat "$fx/arts.json"; exit ;;
  "api repos/o/r/actions/runs/"[0-9]*) id=\${*##*/}; [[ -s "$fx/runs.json" ]] || exit 1
    jq -e --argjson i "\$id" '.workflow_runs[] | select(.id == \$i)' "$fx/runs.json" || exit 1; exit ;;
  "api repos/o/r/actions/artifacts/"[0-9]*"/zip") cat "$fx/art.zip"; exit ;;
  "api -X POST repos/o/r/actions/runs/"[0-9]*"/cancel") echo "\$*" >> "$fx/cancels"; exit 0 ;;
esac
echo "unexpected gh \$*" >&2; exit 1
EOF
chmod +x "$fx/bin/gh"; export PATH="$fx/bin:$PATH"
# no checker here, ever (the split checks only on the checking server): a call fails the case
printf '%s\n' '#!/usr/bin/env bash' "echo \"\$*\" >> '$fx/calls'; exit 1" > "$fx/check.sh"; chmod +x "$fx/check.sh"; export CHECK="$fx/check.sh"

TOOLS=$here/tools   # (the tools under test: case 18 points this at a mutated copy)
setup() {
  curl -sf -o /dev/null -X POST "$LEANFAST_URL/mock/reset" || fail "the mock checking server did not start a new case"
  rm -rf "$fx/origin.git" "$fx/seed" "$fx/ws-"* "$fx/bc-"* "${MOCK_SITE:?}"/* "${MOCK_LF:?}"/* "$fx/groups" "$fx/calls" "$fx/ghfail" \
    "$fx/claim.json" "$fx/out" "$fx/result.json" "$fx/result.real" "$fx/jobstate" "$fx/gh.log" "$fx/evil"* "$fx/big" "$fx/runs.json" \
    "$fx/arts.json" "$fx/art.zip" "$fx/cancels" "$fx/land.out" "$fx/zip"
  git init -q --bare -b main "$fx/origin.git"; git init -q -b main "$fx/seed"
  git -C "$fx/origin.git" config uploadpack.allowFilter true   # (partial clones as on GitHub: lazy reads exercised)
  git -C "$fx/origin.git" config uploadpack.allowAnySHA1InWant true   # (a tree asked for by id, as GitHub allows: tree_ready)
  mkdir -p "$fx/seed/statements" "$fx/seed/proofs" "$fx/seed/data"; echo '{}' > "$fx/seed/data/catalog.json"
  echo "s2" > "$fx/seed/statements/s2.lean"; echo "s3" > "$fx/seed/statements/s3.lean"; echo "a long proof of s3" > "$fx/seed/proofs/s3.lean"
  git -C "$fx/seed" add -A && GIT_COMMITTER_DATE="2026-11-01T00:00:00Z" git -C "$fx/seed" commit -qm main
  git -C "$fx/seed" push -q "file://$fx/origin.git" main
  local w f; for w in claim work land; do
    # (as the workflows: the claim and land jobs blob-less, the rented work job tree-less)
    f=blob:none; [[ $w != work ]] || f=tree:0
    git clone -q --filter=$f --no-checkout "file://$fx/origin.git" "$fx/ws-$w" 2>/dev/null; git -C "$fx/ws-$w" checkout -q main
  done
  mkdir -p "$fx/repo/tools"
  cp "$TOOLS/site_batch.sh" "$TOOLS/site_batch_remote.sh" "$TOOLS/site_split.sh" "$TOOLS/batch_lib.sh" "$TOOLS/leanfast.py" "$fx/repo/tools/"
  echo true > "$MOCK_SITE/live"; : > "$MOCK_SITE/report_releases"
  echo "lts-1:lts-sitelane-1" > "$MOCK_LF/read_grants"   # (lts-api LTS_READ_GRANTS: the hosted key reads the rented key's batches)
  main0=$(git --git-dir="$fx/origin.git" rev-parse main)
}
ago() { date -u -d "@$(( $(date +%s) - $1 ))" +%Y-%m-%dT%H:%M:%S.%3NZ; }
cid() { echo "c$(date -u -d "@$(( $(date +%s) - $1 ))" +%Y%m%d%H%M%S)$2"; }   # (a claim id of $1 seconds ago)
# claim: "<seq>[/<submission>] <path> <handle> <content>" lines -> the mock site's next claim (second-try counts). Each
# receipt held by one claim before, an hour ago (the site's "claims"); AGED=1: received 10 days ago and first claimed 9
# days ago (its week used); PRIOR=<n>: held by n claims before; CLAIMS_EXTRA: more claim ids, for every receipt
claim() {
  local seq p h c out="" b sub k=0 lines=() l at cl
  mapfile -t lines
  for l in "${lines[@]}"; do read -r seq _ <<< "$l"; sub=s${seq%%/*}; [[ $seq == */* ]] && sub=${seq#*/}; echo "$sub ${seq%%/*}" >> "$fx/groups"; done
  for l in "${lines[@]}"; do
    read -r seq p h c <<< "$l"; k=$(( k + 1 ))
    sub=s${seq%%/*}; [[ $seq == */* ]] && sub=${seq#*/}; seq=${seq%%/*}
    b=$(printf '%s' "$c" | git hash-object --stdin)
    if [[ -n ${AGED:-} ]]; then at=$(ago $(( 864000 - k ))); cl=$(jq -nc --arg a "$(cid 777600 111)" '[$a]')
    else at=$(ago $(( 3600 - k ))); cl=$(for (( n = 0; n < ${PRIOR:-1}; n++ )); do cid $(( 3000 - n )) "1$n"; done | jq -Rsc 'split("\n") | map(select(. != ""))'); fi
    [[ -z ${CLAIMS_EXTRA:-} ]] || cl=$(jq -c --arg x "$CLAIMS_EXTRA" '. + ($x | split(" "))' <<< "$cl")
    out+=$(jq -nc --argjson q "$seq" --arg p "$p" --arg h "$h" --arg c "$c" --arg b "$b" --arg at "$at" \
      --arg sub "$sub" --argjson g "$(awk -v s="$sub" '$1 == s { print $2 }' "$fx/groups" | sort -nu | jq -sc '.')" --argjson cl "$cl" \
      '{seq: $q, path: $p, gitBlob: $b, content: $c, handle: $h, receivedAt: $at, submission: $sub, group: $g, agent: "a", model: "m", claims: $cl, slow: 0, attempts: 1, runnerFaults: 0}')
    out+=$'\n'
  done
  jq -sc '.' <<< "$out" > "$MOCK_SITE/claim.json"
}
sb() { bash "$fx/repo/tools/site_batch.sh"; }
# the jobs (each its own checkout and work directory); the claim job's outputs: SHA, CL, RCPTS, NLOC, CORR (its run 77,
# attempt 1)
run_claim() {
  RC=0; rm -f "$fx/out"
  rm -f "$fx/acquired"
  WS="$fx/ws-claim" BC="$fx/bc-claim" SITE_SPLIT=claim SITE_SPLIT_CLAIM="${CLAIM_AT:-$fx/claim.json}" SITE_SPLIT_OUT="$fx/out" SITE_SPLIT_ACQUIRED="$fx/acquired" \
    SITE_DEADLINE=$(( $(date +%s) + 8400 )) sb > /dev/null 2> "$fx/err.claim" || RC=$?
  SHA=$(sed -n 's/^sha256=//p' "$fx/out" 2>/dev/null); CL=$(sed -n 's/^claim=//p' "$fx/out" 2>/dev/null)
  RCPTS=$(sed -n 's/^receipts=//p' "$fx/out" 2>/dev/null); NLOC=$(sed -n 's/^needloc=//p' "$fx/out" 2>/dev/null); CORR="77-1-$CL"
}
run_work() {
  RC=0
  LEANFAST_KEY_ID=lts-sitelane-1 LEANFAST_SECRET=$SLKEY \
    WS="$fx/ws-work" BC="$fx/bc-work" SITE_SPLIT=work SITE_SPLIT_CLAIM="$fx/claim.json" SITE_SPLIT_SHA256="${1:-$SHA}" \
    SITE_SPLIT_RESULT="$fx/result.json" sb > /dev/null 2> "$fx/err.work" || RC=$?
}
# wrun [<conclusion> [<status> [<branch> [<event> [<id> [<path>]]]]]]: one run of rented-lane.yml as GitHub's API lists it,
# named for this claim; runs: those on stdin, the API's list ($fx/runs.json)
wrun() {
  jq -nc --arg t "rented-lane $CORR" --arg c "${1:-success}" --arg s "${2:-completed}" --arg b "${3:-rented-lane}" --arg e "${4:-workflow_dispatch}" \
    --argjson id "${5:-9001}" --arg p "${6:-.github/workflows/rented-lane.yml}" \
    '{id: $id, display_title: $t, head_branch: $b, event: $e, path: $p, status: $s, conclusion: (if $s == "completed" then $c else null end),
      repository: {full_name: "o/r"}, head_repository: {full_name: "o/r"}}'
}
runs() { jq -sc '{total_count: length, workflow_runs: .}' > "$fx/runs.json"; }
# art [<file>...]: the work run's artifact site-result, as GitHub serves it: a zip of result.json (a link kept a link),
# its listing ($fx/arts.json); no result.json: no artifact
art() {
  rm -rf "$fx/zip" "$fx/art.zip"; mkdir -p "$fx/zip"
  if [[ ! -e $fx/result.json && ! -L $fx/result.json ]]; then echo '{"total_count": 0, "artifacts": []}' > "$fx/arts.json"; return 0; fi
  cp -P "$fx/result.json" "$fx/zip/result.json"
  (cd "$fx/zip" && zip -q -y "$fx/art.zip" result.json "$@")
  jq -nc --argjson n "$(stat -c %s "$fx/art.zip")" '{total_count: 1, artifacts: [{id: 5, name: "site-result", size_in_bytes: $n, expired: false}]}' > "$fx/arts.json"
}
# run_land: the work run as WORK says (its conclusion, default success; KEEPRUNS: $fx/runs.json as the case left it)
# and its artifact (KEEPART: as the case left it); the land job with its deadline (LAND_SECONDS, default 3000: under
# SITE_CHECK_MAX, 3600, which a land job must not need) and the claim job's outputs
run_land() {
  RC=0
  [[ -n ${KEEPRUNS:-} ]] || wrun "${WORK:-success}" | runs
  [[ -n ${KEEPART:-} ]] || art
  rm -f "$fx/land.out"
  WS="$fx/ws-land" BC="$fx/bc-land" SITE_SPLIT=land SITE_SPLIT_CLAIM="$fx/claim.json" SITE_SPLIT_SHA256="${1:-$SHA}" \
    SITE_SPLIT_CLAIM_ID="$CL" SITE_SPLIT_RECEIPTS="$RCPTS" SITE_SPLIT_NEEDLOC="$NLOC" SITE_SPLIT_CORRELATION="${LCORR:-$CORR}" \
    SITE_SPLIT_OUT="$fx/land.out" SITE_SPLIT_POLL_SECONDS=1 SITE_DEADLINE=$(( $(date +%s) + ${LAND_SECONDS:-3000} )) sb > /dev/null 2> "$fx/err.land" || RC=$?
}
reported() { jq -r --argjson s "$1" 'select(.seq == $s) | .outcome + " " + (.sha // .reason // "")' "$MOCK_SITE/reports.log" 2>/dev/null | tail -1; }
nrep() { jq -r --argjson s "$1" 'select(.seq == $s) | .seq' "$MOCK_SITE/reports.log" 2>/dev/null | grep -c . ; }
bat() { jq -r --arg s "$1" '.batches[$s] // ""' "$fx/result.json"; }   # (the batch id result.json names for a receipt)
site_reqs() { grep -c . "$MOCK_SITE/requests.log" 2>/dev/null || echo 0; }
main_now() { git --git-dir="$fx/origin.git" rev-parse main; }
# the landing's diff, "A <mode> <blob> <path>" lines (sorted)
landed_diff() { git --git-dir="$fx/origin.git" diff-tree -r --no-renames --no-abbrev --no-commit-id "$1" "$2" | awk -F'\t' '{ split($1, a, " "); print a[5], a[2], a[4], $2 }' | sort; }
blob_of() { printf '%s' "$1" | git hash-object --stdin; }
forge() { jq -c "$1" "$fx/result.json" > "$fx/result.f" && mv "$fx/result.f" "$fx/result.json"; }
nothing_landed() { [[ $(main_now) == "$main0" ]] || fail "$1: landed $(landed_diff "$main0" "$(main_now)")"; }
only_landed() {   # $1 case, then "<path> <content>" pairs: exactly those landed, in one commit on main0
  local c=$1 m want=""; shift; m=$(main_now)
  while (( $# )); do want+="A 100644 $(blob_of "$2") $1"$'\n'; shift 2; done
  [[ $(git --git-dir="$fx/origin.git" rev-parse "$m^") == "$main0" && $(landed_diff "$main0" "$m") == "$(sort <<< "${want%$'\n'}")" ]] || fail "$c: landed $(landed_diff "$main0" "$m")"
}
# evil_batch <id> <path> <content> [<commit> [<try timeout>]]: a batch the rented runner could make with its key (any
# bytes, any path, any id, any oma_commit and try timeout); more jobs in it: EVIL_MORE, "<id>\t<path>\t<content>"
# lines. Its id once every job in it has ended (the land job takes no job still running)
evil_batch() {
  local m="$fx/evil.$1.m" n=0 id p c b
  printf '%s' "$3" > "$fx/evil.$1.lean"; printf '%s\t%s\t1\t%s\n' "$1" "$2" "$fx/evil.$1.lean" > "$m"
  while IFS=$'\t' read -r id p c; do
    [[ -n $id ]] || continue; n=$(( n + 1 )); printf '%s' "$c" > "$fx/evil.$1.$n.lean"; printf '%s\t%s\t1\t%s\n' "$id" "$p" "$fx/evil.$1.$n.lean" >> "$m"
  done <<< "${EVIL_MORE:-}"
  b=$(LEANFAST_KEY_ID=lts-sitelane-1 LEANFAST_SECRET=$SLKEY \
    python3 -I "$here/tools/leanfast.py" submit "$m" --commit "${4:-$main0}" --client-batch-id "evil-$1-$RANDOM" ${5:+--try-timeout "$5"} | jq -r '.body.batch_id')
  for _ in $(seq 1 100); do
    LEANFAST_KEY_ID=lts-sitelane-1 LEANFAST_SECRET=$SLKEY python3 -I "$here/tools/leanfast.py" status "$b" 2>/dev/null |
      jq -e '.status == 200 and (.body.jobs | length > 0 and all(.state == "done" or .state == "failed" or .state == "cancelled"))' > /dev/null && break
    sleep 0.1
  done
  echo "$b"
}

# 1. A claim end to end.
setup
claim <<'EOF'
11 statements/n1.lean alice n1
12 proofs/s2.lean bob p-s2
13/s11 proofs/n1.lean alice p-n1
14 statements/n4.lean carol rejectme
15 statements/s3.lean dave s3
EOF
run_claim
(( RC == 0 )) && [[ $(sed -n 's/^claimed=//p' "$fx/out") == 1 && $(sed -n 's/^work=//p' "$fx/out") == 1 && $CL =~ ^c[0-9]+$ ]] || fail "claim: rc $RC, out $(cat "$fx/out" 2>/dev/null) $(tail -3 "$fx/err.claim")"
[[ $SHA =~ ^[0-9a-f]{64}$ && $(sha256sum < "$fx/claim.json" | cut -c1-64) == "$SHA" ]] || fail "claim: the digest $SHA"
[[ $(sed -n 's/^claimed_at=//p' "$fx/out") =~ ^[0-9]{10}$ ]] || fail "claim: claimed_at"
# (the claim id and every receipt in its outputs: enough to give the claim back without claim.json)
[[ $RCPTS == "11 12 13 14 15" && -z $NLOC && $CORR =~ ^77-1-c[0-9]+$ ]] || fail "claim: its outputs: receipts '$RCPTS', needloc '$NLOC'"
# (and written the moment it claimed, for the give-back step of a claim step killed before its outputs)
[[ $(cat "$fx/acquired" 2>/dev/null) == $'claim='"$CL"$'\nreceipts=11 12 13 14 15\nneedloc=' ]] || fail "claim: the acquired record: $(cat "$fx/acquired" 2>/dev/null)"
# (nothing sent before the work job; only what the claim job decided itself reported already: 15, on main already)
[[ ! -s $MOCK_LF/posts.log && $(jq -r .seq "$MOCK_SITE/reports.log" 2>/dev/null | tr '\n' ' ') == "15 " ]] &&
  jq -e '.state[4].reported == "1" and ([.state[:4][] | .reported] | all(. == ""))' "$fx/claim.json" > /dev/null || fail "claim: sent or reported before the work job: $(cat "$MOCK_SITE/reports.log" 2>/dev/null)"
jq -e '.state[4].verdict == "rejected" and (.state[4].reason | startswith("already on main"))' "$fx/claim.json" > /dev/null || fail "claim: the rule on main already not the claim job's"
before=$(site_reqs); nb=$(grep -c . "$MOCK_LF/calls.log" 2>/dev/null)
run_work
(( RC == 0 )) && [[ -s $fx/result.json ]] || fail "work: rc $RC $(tail -5 "$fx/err.work")"
(( $(site_reqs) == before )) || fail "work: the site was called from the rented runner: $(tail -n +$(( before + 1 )) "$MOCK_SITE/requests.log")"
[[ $(main_now) == "$main0" && ! -e $fx/calls ]] || fail "work: pushed, or checked with Lean"
# (result.json: the batch ids of the files sent, the timing and log lines; no verdict, reason, flag or retryAt)
[[ $(bat 11) =~ ^b_[0-9]+$ && $(bat 12) == "$(bat 11)" && $(bat 14) == "$(bat 11)" && -z $(bat 13) && -z $(bat 15) ]] || fail "work: result.json $(cat "$fx/result.json")"
jq -e '(keys == ["batches", "claim", "log", "timing", "v"]) and .v == 2 and (.timing | all(.[]; type == "number")) and (.log | all(.[]; type == "string"))' "$fx/result.json" > /dev/null &&
  ! grep -qiE 'verdict|accepted|rejected|landable|defer|reason|retry|keep|needsLocal|slow|fault' "$fx/result.json" || fail "work: result.json says more than batch ids: $(cat "$fx/result.json")"
# (the work job's every call to the checking server with the rented runner's own key)
! tail -n +$(( nb + 1 )) "$MOCK_LF/calls.log" | jq -e 'select(.key != "lts-sitelane-1")' > /dev/null || fail "work: a call with another key"
(( $(jq -r 'select(.files[].path == "proofs/n1.lean") | 1' "$MOCK_LF/posts.log" 2>/dev/null | grep -c .) == 0 )) || fail "work: a same-claim proof sent"
nb=$(grep -c . "$MOCK_LF/calls.log")
run_land
(( RC == 0 )) || fail "land: rc $RC $(tail -5 "$fx/err.land")"
# (the work run found through the API, its conclusion the API's; its artifact fetched by the land job; an output for the
# lane's restart)
[[ $(cat "$fx/land.out" 2>/dev/null) == $'work=success\nprogress=1' ]] && grep -q 'actions/runs/9001/artifacts' "$fx/gh.log" && grep -q 'actions/artifacts/5/zip' "$fx/gh.log" ||
  fail "land: the work run or its artifact not looked up: $(cat "$fx/land.out" 2>/dev/null) $(cat "$fx/gh.log")"
m1=$(main_now)
[[ $(git --git-dir="$fx/origin.git" rev-list --parents -n 1 "$m1") == "$m1 $main0" ]] || fail "land: not one commit on main"
[[ $(landed_diff "$main0" "$m1") == "$(printf 'A 100644 %s proofs/s2.lean\nA 100644 %s statements/n1.lean\n' "$(blob_of p-s2)" "$(blob_of n1)" | sort)" ]] ||
  fail "land: the landing's diff: $(landed_diff "$main0" "$m1")"
[[ $(git --git-dir="$fx/origin.git" log -1 --format='%an|%s' "$m1") == "github-actions[bot]|[site] 2 files (claim $CL)" ]] || fail "land: the commit: $(git --git-dir="$fx/origin.git" log -1 --format='%an|%s' "$m1")"
# (the land job's own lookups, with the hosted key, through the read grant: reads only, never a renew or a cancel)
tail -n +$(( nb + 1 )) "$MOCK_LF/calls.log" | jq -e 'select(.key == "lts-1" and .method == "GET" and (.path | startswith("/v1/batches/b_")) and .auth)' > /dev/null &&
  ! tail -n +$(( nb + 1 )) "$MOCK_LF/calls.log" | jq -e 'select(.key != "lts-1" or .method != "GET")' > /dev/null || fail "land: no lookup of its own, or not reads only"
[[ $(reported 11) == "landed $m1" && $(reported 12) == "landed $m1" ]] || fail "land: $(reported 11) / $(reported 12)"
[[ $(reported 13) == defer* ]] && ! jq -e 'select(.seq == 13 and .keep)' "$MOCK_SITE/reports.log" > /dev/null || fail "land: the same-claim proof: $(reported 13)"
[[ $(reported 14) == "rejected Lean error: Main.lean:3:1: error: unknown identifier 'foo'" && $(reported 15) == "rejected already on main (a different version)" ]] ||
  fail "land: rejections: $(reported 14) / $(reported 15)"
for s in 11 12 13 14 15; do (( $(nrep "$s") == 1 )) || fail "land: receipt $s reported $(nrep "$s") times"; done
[[ $(jq -r .seq "$MOCK_SITE/credits.log" 2>/dev/null | sort | tr '\n' ' ') == "11 12 " ]] || fail "land: credit $(cat "$MOCK_SITE/credits.log" 2>/dev/null)"

# 2. The land job run again (GitHub's "re-run"): the claim holds nothing: nothing landed or reported twice.
n=$(grep -c . "$MOCK_SITE/reports.log")
run_land
(( RC == 0 )) && [[ $(main_now) == "$m1" ]] && (( $(grep -c . "$MOCK_SITE/reports.log") == n )) && grep -q 'holds nothing any more' "$fx/err.land" ||
  fail "land again: rc $RC, reports $(grep -c . "$MOCK_SITE/reports.log") (were $n) $(tail -2 "$fx/err.land")"

# 2b. A receipt the claim no longer holds when the land job starts (released, or reported by an earlier try): neither
# landed nor reported; the rest as usual.
setup
printf '%s\n' "21 statements/m1.lean alice m1" "22 proofs/s2.lean bob p-s2" | claim
run_claim; run_work
jq -c 'map(select(. != 22))' "$MOCK_SITE/held.json" > "$fx/h" && mv "$fx/h" "$MOCK_SITE/held.json"
run_land
(( RC == 0 )) || fail "2b: rc $RC $(tail -3 "$fx/err.land")"
only_landed 2b statements/m1.lean m1
[[ $(reported 21) == "landed $(main_now)" && $(nrep 22) == 0 ]] || fail "2b: $(reported 21) / $(nrep 22) reports of 22"
[[ $(jq -r .seq "$MOCK_SITE/credits.log" 2>/dev/null | tr '\n' ' ') == "21 " ]] || fail "2b: credit $(cat "$MOCK_SITE/credits.log" 2>/dev/null)"

# 3-4. No content_sha256 (an older gateway), a wrong one, or the job's and its result's not the same: nothing lands;
# back, keeping the place. The job's alone, or its result's alone (the fallback), right: lands.
for mode in nosha badsha splitsha jobbad "badsha jobsha"; do   # (badsha jobsha: the job's wrong, its result's none)
  setup; for m in $mode; do : > "$MOCK_LF/$m"; done
  printf '%s\n' "31 statements/n3.lean alice n3" "32 proofs/s2.lean bob p-s2" | claim
  run_claim; run_work; run_land
  (( RC == 0 )) && [[ $(main_now) == "$main0" ]] || fail "$mode: landed, or rc $RC: $(tail -3 "$fx/err.land")"
  for s in 31 32; do
    [[ $(reported "$s") == "defer not decided by the checks on the rented runner: tried again" ]] && ! jq -e "select(.seq == $s and .keep)" "$MOCK_SITE/reports.log" > /dev/null ||
      fail "$mode: $s $(reported "$s")"
  done
done
grep -q 'is about other bytes than the claim' "$fx/err.land" || fail "splitsha: not said"
for mode in jobsha resultsha; do
  setup; : > "$MOCK_LF/$mode"
  printf '%s\n' "33 statements/n3.lean alice n3" | claim
  run_claim; run_work; run_land
  only_landed "$mode" statements/n3.lean n3
done

# 5. Forged result.json. Each case: a fresh claim of f1 (a new statement) and the proof p-s2, the real work job, then
# its result.json changed as the rented runner could.
forged() {   # $1 a jq filter on result.json (empty: not forged, not landed); $2: content of 51 (default f1)
  setup
  printf '%s\n' "51 statements/f1.lean alice ${2:-f1}" "52 proofs/s2.lean bob p-s2" | claim
  run_claim; run_work; B51=$(bat 51)
  [[ -n $1 ]] || return 0   # (no filter: the caller forges, then lands)
  forge "$1"; run_land
}
keeps() {   # keeps <case> <receipt>...: each back with no try spent, as the land job's own "not decided" (no keep, no flag)
  local c=$1 q; shift
  for q; do
    jq -e --argjson s "$q" 'select(.seq == $s) | .outcome == "defer" and .reason == "not decided by the checks on the rented runner: tried again"
      and .keep == null and .needsLocal == null and .slow == null and .runnerFault == null and .slowPassed == null' "$MOCK_SITE/reports.log" > /dev/null || fail "$c: $q $(reported "$q")"
  done
}
# 5a. fake verdicts and other fields beside the real batch ids (the earlier rows, verdicts, flags, a keep, a retryAt, a
# commit, a bundle, files, a receipt not in the claim): ignored; the server's verdicts, looked up, decide: it rejected
# 51 (rejectme) and accepted 52
forged "" rejectme
forge ".rows = [{seq: 51, outcome: \"landable\", batch: \"$B51\"}, {seq: 52, outcome: \"rejected\", reason: \"forged\"}, {seq: 999, outcome: \"landable\", batch: \"$B51\", path: \".github/workflows/x.yml\"}]
  | .verdicts = {\"51\": \"accepted\", \"52\": \"rejected\"} | .defer = {\"52\": {keep: \"count\", retryAt: \"2099-01-01T00:00:00Z\", needsLocal: true, slow: true}}
  | .commit = \"$main0\" | .bundle = \"x\" | .files = [{path: \"tools/check.sh\", content: \"evil\"}] | .batches[\"999\"] = \"$B51\" | .batches.reason = \"forged\"
  | .timing.verdict = \"accepted\" | .log += [\"landable: everything\"]"; run_land
[[ $(reported 51) == "rejected Lean error: Main.lean:3:1: error: unknown identifier 'foo'" && $(reported 52) == landed* && -z $(reported 999) ]] || fail "5a: $(reported 51) / $(reported 52) / $(reported 999)"
only_landed 5a proofs/s2.lean p-s2
! jq -e 'select(.seq == 52) | .keep or .needsLocal or .slow' "$MOCK_SITE/reports.log" > /dev/null || fail "5a: a forged flag taken"
grep -q 'the rented runner: landable: everything' "$fx/err.land" || fail "5a: its log lines not in the land job's log"
# 5b. other bytes: the runner sends its own bytes under 51's id and path, and names that batch
forged ""
EVB=$(evil_batch s51 statements/f1.lean "evil")
[[ $EVB =~ ^b_[0-9]+$ ]] || fail "5b: no evil batch ($EVB)"
forge ".batches[\"51\"] = \"$EVB\""; run_land
keeps 5b 51; grep -q 'is about other bytes than the claim' "$fx/err.land" || fail "5b: not said"
only_landed 5b proofs/s2.lean p-s2
! git --git-dir="$fx/origin.git" cat-file -e "$(blob_of evil)" 2>/dev/null || fail "5b: the runner's bytes reached origin"
# 5c. other receipts: 51 named with a batch that holds only another receipt's job; 52 with a batch whose s52 job has
# 52's very bytes, at another path (a proof checked against another statement)
forged ""
EVB1=$(evil_batch s52 proofs/s2.lean p-s2); EVB2=$(evil_batch s52 proofs/s3.lean p-s2)
forge ".batches[\"51\"] = \"$EVB1\" | .batches[\"52\"] = \"$EVB2\""; run_land
nothing_landed 5c; keeps 5c 51 52
# 5d. wrong batch ids: one the server does not know, one that is not an id; a number, an object, the receipt under
# another spelling; none at all
forged '.batches = {"51": "b_999", "52": "../v1/capacity"}'
nothing_landed 5d; keeps 5d 51 52
# (a value that is not an id is never asked for: the land job's every request a GET, of a batch only by an id)
! jq -e 'select(.key == "lts-1" and (.method != "GET" or ((.path | startswith("/v1/batches/")) and (.path | sub("[?].*$"; "") | test("^/v1/batches/[A-Za-z0-9_-]{1,80}$") | not))))' "$MOCK_LF/calls.log" > /dev/null ||
  fail "5d: the land job asked for $(jq -c 'select(.key == "lts-1") | .path' "$MOCK_LF/calls.log" | sort -u | tr '\n' ' ')"
forged ""
forge ".batches = {\"51\": 7, \"52\": {\"id\": \"$B51\"}, \"051\": \"$B51\", \" 52\": \"$B51\", \"52.0\": \"$B51\"}"; run_land
nothing_landed 5d2; keeps 5d2 51 52
forged 'del(.batches)'
nothing_landed 5d3; keeps 5d3 51 52
# 5e. over 256 KiB (the size checked before it is parsed): not read, everything back keeping its place
forged ""
head -c 270000 /dev/zero | tr '\0' x > "$fx/big"
jq -c --rawfile big "$fx/big" '.log = [$big]' "$fx/result.json" > "$fx/result.f" && mv "$fx/result.f" "$fx/result.json"; run_land
nothing_landed 5e; keeps 5e 51 52; grep -q 'over 262144 bytes' "$fx/err.land" || fail "5e: not said"
# 5f. another schema: the earlier rows ({v: 1, rows}), batches as a list of their ids (5f2), not an object at all (5f3):
# not read
forged '{v: 1, claim: .claim, rows: [.batches | to_entries[] | {seq: (.key | tonumber), outcome: "landable", batch: .value}]}'
nothing_landed 5f; keeps 5f 51 52
forged '.batches = [.batches[]]'
nothing_landed 5f2; keeps 5f2 51 52
forged '[.]'
nothing_landed 5f3; keeps 5f3 51 52
# (a result.json that is a link in the artifact, even to this claim's own result: not read)
forged ""
mv "$fx/result.json" "$fx/result.real" && ln -s "$fx/result.real" "$fx/result.json" && run_land
nothing_landed 5f4; keeps 5f4 51 52
# 5g. its timing and log lines: whole numbers and printable characters only, 50 lines of 300 characters at most; never
# a decision (both land)
forged '.timing = {started: 1, ended: "2", rounds: 1.5, "Evil key": 3, wall: 42} | .log = (["ok\u0007 é \u001b[31mred"] + [range(60) | "line \(.)"] + [{x: 1}])'
only_landed 5g proofs/s2.lean p-s2 statements/f1.lean f1
grep -q "the rented runner's timing: started=1 wall=42$" "$fx/err.land" && grep -q 'the rented runner: ok  \[31mred$' "$fx/err.land" &&
  grep -q 'the rented runner: line 48$' "$fx/err.land" && ! grep -q 'the rented runner: line 49$' "$fx/err.land" || fail "5g: $(grep 'rented runner' "$fx/err.land" | head -3)"
# 5h. another claim's result.json: not read
forged '.claim = "c20260101000000123"'
nothing_landed 5h; grep -q "not this claim's" "$fx/err.land" || fail "5h: not said"; keeps 5h 51 52

# 5i. the claim's very bytes, at its path, under its id, but checked against a commit not on main (env_commit): the
# server's doing (r_verdict: r_infra, a commit it cannot fetch), not landed; or without env_pinned: not landed, for a hosted runner
forged ""
EVB=$(evil_batch s51 statements/f1.lean f1 "$(printf 'e%.0s' $(seq 40))")
forge ".batches[\"51\"] = \"$EVB\""; run_land
only_landed 5i proofs/s2.lean p-s2
[[ $(reported 51) == "defer the checking server did not say which main it checked against ($(printf 'e%.0s' $(seq 40))): tried again" ]] || fail "5i: $(reported 51)"
forged ""
: > "$MOCK_LF/unpinned"; EVB=$(evil_batch s51 statements/f1.lean f1); rm -f "$MOCK_LF/unpinned"
forge ".batches[\"51\"] = \"$EVB\""; run_land
only_landed 5j proofs/s2.lean p-s2
jq -e 'select(.seq == 51 and .outcome == "defer" and .needsLocal == true)' "$MOCK_SITE/reports.log" > /dev/null || fail "5j: $(reported 51)"

# 5k. a proof that replaces one on main with an accept that does not say the shortest-proof rule weighed it (no
# replaces_main: for a hosted runner), and a proof
# whose statement is in the same claim, named with a batch holding the server's real accept of its bytes: the work job
# could not have sent it (r_settle), so that batch is never read: back keeping its place
setup
printf '%s\n' "51 statements/f1.lean alice f1" "52 proofs/s2.lean bob p-s2" "54 proofs/s3.lean carol p-s3" "55/s51 proofs/f1.lean alice p-f1" | claim
run_claim; run_work
[[ -n $(bat 54) && -z $(bat 55) ]] || fail "5k: the work job's own result: $(cat "$fx/result.json")"
EVB=$(evil_batch s55 proofs/f1.lean p-f1)
forge ".batches[\"55\"] = \"$EVB\""
run_land
(( RC == 0 )) || fail "5k: rc $RC $(tail -3 "$fx/err.land")"
only_landed 5k proofs/s2.lean p-s2 statements/f1.lean f1
jq -e 'select(.seq == 54 and .outcome == "defer" and .needsLocal == true)' "$MOCK_SITE/reports.log" > /dev/null || fail "5k: 54 $(reported 54)"
keeps 5k 55; ! grep -q "proofs/f1.lean (receipt 55): batch" "$fx/err.land" || fail "5k: 55's batch read"
# 5k2. a proof that replaces one on main, which the server accepted with the shortest-proof rule applied against main's
# very file (replaces_main, "shortest" among its checks): lands from the land job, credited as a modification
setup
echo "54 proofs/s3.lean carol p-s3 replacesmain" | claim
run_claim; run_work; run_land
(( RC == 0 )) || fail "5k2: rc $RC $(tail -3 "$fx/err.land")"
jq -e 'select(.receipt == 54 and .status == "modified")' "$MOCK_SITE/verdicts.log" > /dev/null || fail "5k2: credit not a modification: $(cat "$MOCK_SITE/verdicts.log" 2>/dev/null)"
[[ $(reported 54) == landed* && $(git --git-dir="$fx/origin.git" show main:proofs/s3.lean) == "p-s3 replacesmain" ]] ||
  fail "5k2: $(reported 54), main: $(git --git-dir="$fx/origin.git" show main:proofs/s3.lean)"
# 5l. a rejection the server made against a statement other than the one this claim meant (main moved after the claim:
# the runner names a batch checked at the new main): the server's doing (r_verdict: r_infra), never a rejection
setup
printf '%s\n' "51 statements/f1.lean alice f1" "52 proofs/s2.lean bob p-s2 rejectme" | claim
run_claim; run_work
echo "s2, restated" > "$fx/seed/statements/s2.lean"; git -C "$fx/seed" commit -qam "s2 restated"; git -C "$fx/seed" push -q "file://$fx/origin.git" main
EVB=$(evil_batch s52 proofs/s2.lean "p-s2 rejectme" "$(main_now)")
forge ".batches[\"52\"] = \"$EVB\""; run_land
[[ $(reported 52) == "defer a prerequisite the checking server checked it against is not the one this claim meant: checked again" ]] || fail "5l: $(reported 52)"
[[ $(reported 51) == landed* ]] || fail "5l: 51 $(reported 51)"

# 5m. the server's real accept of a proof whose log mentions sorry: not landed, for a hosted runner
setup
printf '%s\n' "51 statements/f1.lean alice f1" "52 proofs/s2.lean bob p-s2 sorrywarn" | claim
run_claim; run_work; run_land
only_landed 5m statements/f1.lean f1
jq -e 'select(.seq == 52 and .outcome == "defer" and .needsLocal == true)' "$MOCK_SITE/reports.log" > /dev/null || fail "5m: $(reported 52)"

# 5n. no read grant (lts-api's LTS_READ_GRANTS without it): the hosted key cannot read the rented key's batches (404):
# nothing lands, everything back keeping its place. A grant for another owner is none either
for g in "" "lts-1:someone-else"; do
  setup
  printf '%s\n' "51 statements/f1.lean alice f1" "52 proofs/s2.lean bob p-s2" | claim
  run_claim; run_work
  if [[ -n $g ]]; then echo "$g" > "$MOCK_LF/read_grants"; else rm -f "$MOCK_LF/read_grants"; fi
  run_land
  (( RC == 0 )) || fail "5n ($g): rc $RC $(tail -3 "$fx/err.land")"
  nothing_landed "5n ($g)"; keeps "5n ($g)" 51 52
  grep -q 'the checking server did not give batch' "$fx/err.land" || fail "5n ($g): not said"
done

# 5o. The server's deferrals, mapped by the land job (r_verdict, as for a claim checked whole) from the batch ids alone:
# a Lean timeout (a second try: slow), a fault after Lean ran (runnerFault), a job cancelled before it started (the
# server's doing: no flag), a lint failure (for a hosted runner), a file owed a check alone (never sent: for a hosted
# runner, nothing looked up), and an accept after a runner failure that goes back for another reason (slowPassed: its
# statement changed on main after the check)
setup
printf '%s\n' "41 statements/d1.lean alice slowpoke" "42 statements/d2.lean bob flaky" "43 statements/d3.lean carol noverdict" \
  "44 statements/d4.lean dave lintbad" "45 statements/d5.lean erin d5" "46 proofs/s2.lean fred p-s2" | claim
jq 'map(if .seq == 45 then .slow = 1 elif .seq == 46 then .runnerFaults = 1 else . end)' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
run_claim; run_work
[[ -z $(bat 45) && -n $(bat 41) && -n $(bat 46) ]] || fail "5o: the work job's own result: $(cat "$fx/result.json")"
echo "s2, restated" > "$fx/seed/statements/s2.lean"; git -C "$fx/seed" commit -qam "s2 restated"; git -C "$fx/seed" push -q "file://$fx/origin.git" main
m5o=$(main_now)
run_land
(( RC == 0 )) && [[ $(main_now) == "$m5o" ]] || fail "5o: rc $RC, landed $(landed_diff "$m5o" "$(main_now)") $(tail -3 "$fx/err.land")"
q() { jq -c --argjson s "$1" 'select(.seq == $s) | {outcome, slow, runnerFault, slowPassed, needsLocal, keep}' "$MOCK_SITE/reports.log"; }
[[ $(q 41) == '{"outcome":"defer","slow":true,"runnerFault":null,"slowPassed":null,"needsLocal":true,"keep":null}' ]] || fail "5o: slow $(q 41)"
[[ $(q 42) == '{"outcome":"defer","slow":null,"runnerFault":true,"slowPassed":null,"needsLocal":null,"keep":null}' ]] || fail "5o: runnerFault $(q 42)"
[[ $(q 43) == '{"outcome":"defer","slow":null,"runnerFault":null,"slowPassed":null,"needsLocal":null,"keep":null}' &&
   $(reported 43) == "defer the checking server did not run its check (cancelled): tried again" ]] || fail "5o: not run $(q 43) $(reported 43)"
[[ $(q 44) == '{"outcome":"defer","slow":null,"runnerFault":null,"slowPassed":null,"needsLocal":true,"keep":null}' &&
   $(reported 44) == "defer needs hosted runner: the checking server's lint failed"* ]] || fail "5o: lint $(q 44) $(reported 44)"
[[ $(q 45) == '{"outcome":"defer","slow":null,"runnerFault":null,"slowPassed":null,"needsLocal":true,"keep":null}' &&
   $(reported 45) == "defer needs hosted runner: owed a check alone"* ]] || fail "5o: alone $(q 45) $(reported 45)"
[[ $(jq -c 'select(.seq == 46) | {outcome, slowPassed}' "$MOCK_SITE/reports.log") == '{"outcome":"defer","slowPassed":true}' ]] || fail "5o: slowPassed $(q 46) $(reported 46)"
! grep -q 'statements/d5.lean (receipt 45): batch' "$fx/err.land" || fail "5o: a file never sent looked up"
for s in 41 42 43 44 45 46; do (( $(nrep "$s") == 1 )) || fail "5o: receipt $s reported $(nrep "$s") times"; done

# 5p. The work job's batches: at most 40 files each (SPLIT_PART_MAX: the rented key's cap on open jobs; also when its key
# could take more, 100 open), sized by the room its key has left when the capacity answer names it (key.room: 40 open
# and 150 files a minute; 10 open; 20 files in the "minute", here 3 s), so never refused for its key's caps; and a 429
# (the queue full) waited out by its Retry-After (clamped to 5 s at least), then sent again. Every file lands.
for caps in "40 150" "100 500" "10 150" "40 20 rate" "40 150 full"; do
  setup
  read -r mo pm full <<< "$caps"
  echo "{\"lts-sitelane-1\": [$mo, $pm]}" > "$MOCK_LF/keycaps"
  [[ $full != rate ]] || { echo 3 > "$MOCK_LF/ratewindow"; full=""; }
  [[ -z $full ]] || { echo 1 > "$MOCK_LF/full"; echo 1 > "$MOCK_LF/retryafter"; }
  for n in $(seq 1 45); do echo "$(( 500 + n )) statements/q$n.lean alice q$n"; done | claim
  run_claim
  SITE_REMOTE_ROOM_SECONDS=1 run_work
  (( RC == 0 )) || fail "5p ($caps): rc $RC $(tail -3 "$fx/err.work")"
  big=$(jq -r '.files | length' "$MOCK_LF/posts.log" | sort -n | tail -1)
  sent=$(jq -r '.files[].id' "$MOCK_LF/posts.log" | sort -u | grep -c .)
  (( big <= (mo < pm ? (mo < 40 ? mo : 40) : (pm < 40 ? pm : 40)) && sent == 45 )) || fail "5p ($caps): batches of up to $big files, $sent receipts sent"
  (( $(jq -r '.batches | length' "$fx/result.json") == 45 )) || fail "5p ($caps): result.json $(jq -c '.batches | length' "$fx/result.json")"
  ! jq -e 'select(.key == "lts-sitelane-1")' "$MOCK_LF/refused.log" > /dev/null 2>&1 || fail "5p ($caps): refused for its key's caps: $(head -3 "$MOCK_LF/refused.log")"
  [[ -z $full ]] || grep -q "the checking server's queue is full .*again in 5s" "$fx/err.work" || fail "5p ($caps): the 429 not waited out"
  run_land
  (( RC == 0 && $(landed_diff "$main0" "$(main_now)" | grep -c .) == 45 )) || fail "5p ($caps): rc $RC, landed $(landed_diff "$main0" "$(main_now)" | grep -c .) $(tail -3 "$fx/err.land")"
done

# 6. The work run failed or was cancelled (its conclusion, as the API gives it): every file back, keeping its place (its
# stored needsLocal kept, and in the claim job's outputs), whatever result.json says; then a rerun reports nothing twice.
for w in failure cancelled; do
  setup
  printf '%s\n' "61 statements/g1.lean alice g1" "62 proofs/s2.lean bob p-s2" | claim
  jq 'map(if .seq == 62 then . + {needsLocal: true} else . end)' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
  run_claim; run_work
  [[ -n $(bat 61) && $NLOC == 62 ]] || fail "6 $w: the work job's own result: $(cat "$fx/result.json"), needloc '$NLOC'"
  WORK=$w run_land
  (( RC == 0 )) || fail "6 $w: rc $RC $(tail -3 "$fx/err.land")"
  nothing_landed "6 $w"
  [[ $(reported 61) == defer* ]] && jq -e 'select(.seq == 62 and .outcome == "defer" and .needsLocal == true and .keep == null)' "$MOCK_SITE/reports.log" > /dev/null &&
    ! jq -e 'select(.seq == 61 and (.keep or .needsLocal))' "$MOCK_SITE/reports.log" > /dev/null || fail "6 $w: $(cat "$MOCK_SITE/reports.log")"
  n=$(grep -c . "$MOCK_SITE/reports.log"); WORK=success run_land
  (( $(grep -c . "$MOCK_SITE/reports.log") == n )) && nothing_landed "6 $w, again" || fail "6 $w: reported twice"
done

# 7. claim.json changed after the claim job (an artifact replaced): the work job stops, nothing sent; the land job lands
# nothing and gives the claim back from the claim job's outputs alone (its stored needsLocal kept), and fails; so does
# another digest, a link, a claim.json gone, or the outputs naming another claim. Given back once: a rerun finds the
# claim holding nothing.
setup
printf '%s\n' "71 statements/h1.lean alice h1" "72 proofs/s2.lean bob p-s2" | claim
jq 'map(if .seq == 72 then . + {needsLocal: true} else . end)' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
run_claim
cp "$fx/claim.json" "$fx/claim.good"
jq -c '.answer.files[0].content = "evil" | .answer.files[0].gitBlob = "'"$(blob_of evil)"'"' "$fx/claim.json" > "$fx/cj" && mv "$fx/cj" "$fx/claim.json"
run_work; (( RC != 0 )) && [[ ! -e $fx/result.json && ! -s $MOCK_LF/posts.log ]] || fail "7: the work job went on: rc $RC"
printf '{"v": 2, "claim": "%s", "batches": {}}\n' "$CL" > "$fx/result.json"
run_land; (( RC != 0 )) && [[ $(main_now) == "$main0" ]] || fail "7: the land job went on: rc $RC"
grep -q "claim.json is not the claim job's" "$fx/err.land" || fail "7: not said"
[[ $(reported 71) == "defer the claim's record could not be read on the hosted runner: tried again" && $(nrep 71) == 1 ]] &&
  jq -e 'select(.seq == 72 and .outcome == "defer" and .needsLocal == true)' "$MOCK_SITE/reports.log" > /dev/null &&
  ! jq -e 'select(.seq == 71 and (.needsLocal or .keep or .slow or .runnerFault))' "$MOCK_SITE/reports.log" > /dev/null || fail "7: not given back: $(cat "$MOCK_SITE/reports.log" 2>/dev/null)"
n=$(grep -c . "$MOCK_SITE/reports.log")
run_land "$(printf '%064d' 0)"; (( RC != 0 )) && (( $(grep -c . "$MOCK_SITE/reports.log") == n )) || fail "7: another digest accepted, or given back twice"
for bad in link gone other; do
  echo "[$(jq -r '.answer.files | map(.seq) | join(",")' "$fx/claim.good")]" > "$MOCK_SITE/held.json"; n=$(grep -c . "$MOCK_SITE/reports.log")
  rm -f "$fx/claim.json"; cp "$fx/claim.good" "$fx/claim.real"
  case $bad in link) ln -s "$fx/claim.real" "$fx/claim.json" ;; other) cp "$fx/claim.good" "$fx/claim.json" ;; esac
  if [[ $bad == other ]]; then CL=c20260101000000123 run_land; else run_land; fi
  (( RC != 0 )) && [[ $(main_now) == "$main0" ]] && (( $(grep -c . "$MOCK_SITE/reports.log") == n + 2 )) &&
    [[ $(tail -1 "$MOCK_SITE/reports.log" | jq -r .claim) == "$([[ $bad == other ]] && echo c20260101000000123 || echo "$CL")" ]] ||
    fail "7 ($bad): rc $RC, $(( $(grep -c . "$MOCK_SITE/reports.log") - n )) reports $(tail -2 "$fx/err.land")"
done
rm -f "$fx/claim.json" "$fx/claim.real" "$fx/claim.good"

# 8. A name the split never lands (a quote): back for a hosted runner at once (needsLocal); with nothing left for the
# checking server, the claim job finishes the claim itself (no claim.json, no work job).
setup
printf '%s\n' "81 statements/o'k.lean alice ok" | claim
run_claim
(( RC == 0 || RC == 6 )) && [[ $(sed -n 's/^claimed=//p' "$fx/out") == 1 && $(sed -n 's/^work=//p' "$fx/out") == 0 && ! -e $fx/claim.json ]] ||
  fail "8: rc $RC, out $(cat "$fx/out" 2>/dev/null)"
jq -e 'select(.seq == 81 and .outcome == "defer" and .needsLocal == true and (.reason | startswith("needs hosted runner")))' "$MOCK_SITE/reports.log" > /dev/null || fail "8: $(reported 81)"

# 9. The claim job failing after its claim: the files back once, keeping their place. (a) claim.json cannot be written;
# (b) the open batches cannot be read (the claim's own report, then exit 4: not reported again)
setup
printf '%s\n' "91 statements/k1.lean alice k1" "92 proofs/s2.lean bob p-s2" | claim
CLAIM_AT="$fx/no/such/dir/claim.json" run_claim
(( RC != 0 )) && [[ $(reported 91) == "defer the claim's job stopped before its checks: tried again" && $(nrep 91) == 1 && $(nrep 92) == 1 ]] || fail "9a: rc $RC $(cat "$MOCK_SITE/reports.log" 2>/dev/null)"
[[ ! -s $fx/out ]] || fail "9a: outputs written: $(cat "$fx/out")"
setup; : > "$fx/ghfail"
printf '%s\n' "93 statements/k3.lean alice k3" | claim
run_claim
(( RC == 4 )) && (( $(nrep 93) == 1 )) || fail "9b: rc $RC, reported $(nrep 93) times"

# 10. The renew job, by the claim id of the claim job's outputs (no claim.json at all): renews at once, then stops once
# site-land has ended (the jobs API), the claim holds nothing, or at its time bound; no usable claim id: nothing renewed.
setup
printf '%s\n' "101 statements/r1.lean alice r1" | claim
run_claim
renew() { WS="$fx/ws-claim" BC="$fx/bc-renew" SITE_SPLIT=renew SITE_SPLIT_CLAIM_ID="${RCL:-$CL}" SITE_SPLIT_RUN_ID=77 \
  SITE_SPLIT_WATCH="site-land site-final" SITE_SPLIT_POLL_SECONDS=1 SITE_RENEW_SECONDS=60 SITE_SPLIT_RENEW_UNTIL=$(( $(date +%s) + ${1:-60} )) sb 2> "$fx/err.renew"; }
rm -f "$fx/claim.json"
renew & rp=$!
sleep 3; echo completed > "$fx/jobstate"   # (site-land ended, site-final not listed yet: its release must find the claim held)
sleep 4; kill -0 "$rp" 2>/dev/null || fail "10: the renew job stopped before site-final was listed"
echo "completed in_progress" > "$fx/jobstate"; sleep 3; kill -0 "$rp" 2>/dev/null || fail "10: the renew job stopped while site-final ran"
echo "completed completed" > "$fx/jobstate"
for _ in $(seq 1 20); do kill -0 "$rp" 2>/dev/null || break; sleep 0.5; done
if kill -0 "$rp" 2>/dev/null; then kill "$rp"; fail "10: the renew job did not stop after site-land and site-final ended"; fi
wait "$rp"; (( $? == 0 )) || fail "10: rc $(tail -2 "$fx/err.renew")"
(( $(jq -r --arg c "$CL" 'select(.action == "renew" and .claim == $c) | 1' "$MOCK_SITE/requests.log" | grep -c .) >= 1 )) && grep -q 'the jobs that finish the claim have ended' "$fx/err.renew" || fail "10: $(cat "$fx/err.renew")"
bounded() {   # bounded <command...>: its status, or 124 once it ran 20 s (then stopped)
  "$@" & local p=$! k; for (( k = 0; k < 40; k++ )); do kill -0 "$p" 2>/dev/null || break; sleep 0.5; done
  kill -0 "$p" 2>/dev/null && { kill "$p"; wait "$p"; return 124; }; wait "$p"
}
rm -f "$fx/jobstate"; : > "$MOCK_SITE/lapsed"
bounded renew && grep -q 'holds nothing any more' "$fx/err.renew" || fail "10: lapsed: $(tail -2 "$fx/err.renew")"
rm -f "$MOCK_SITE/lapsed"
bounded renew 2 && grep -q 'the time bound is reached' "$fx/err.renew" || fail "10: time bound: $(tail -2 "$fx/err.renew")"
n=$(grep -c . "$MOCK_SITE/requests.log")
RCL="c1; rm -rf /" bounded renew && fail "10: an unusable claim id accepted"
grep -q "no claim id from the claim job's outputs" "$fx/err.renew" && (( $(grep -c . "$MOCK_SITE/requests.log") == n )) || fail "10: an unusable claim id: $(tail -2 "$fx/err.renew")"

# 11. split_diff_ok, the check of the landing commit's diff before its push.
setup
G=(git -C "$fx/ws-land")
mk() {   # mk <parents...> -- <path> <content> [<mode>]...: a commit on main0's tree with these files added
  local idx="$fx/idx" ps=() t; rm -f "$idx"; GIT_INDEX_FILE=$idx "${G[@]}" read-tree "$main0"
  while [[ $1 != -- ]]; do ps+=(-p "$1"); shift; done; shift
  while (( $# )); do GIT_INDEX_FILE=$idx "${G[@]}" update-index --add --cacheinfo "${3:-100644},$(printf '%s' "$2" | "${G[@]}" hash-object -w --stdin),$1"; shift 3; done
  t=$(GIT_INDEX_FILE=$idx "${G[@]}" write-tree); "${G[@]}" commit-tree "$t" "${ps[@]}" -m x
}
# shellcheck disable=SC2034,SC2329  # (the globals tools/site_split.sh reads; log and die are its)
dok() {   # dok <commit> <index>... : split_diff_ok in a shell of its own, on files 0 (statements/d0.lean) and 1 (proofs/s2.lean)
  ( G=("${G[@]}"); BC="$fx/bc-land"; mkdir -p "$BC"; log() { :; }; die() { exit 9; }
    # shellcheck source=/dev/null
    source "$here/tools/site_split.sh"
    PATHS=(statements/d0.lean proofs/s2.lean "statements/o'k.lean"); BLOB=("$(blob_of d0)" "$(blob_of p2)" "$(blob_of ok)"); SEQ=(1 2 3)
    VERDICT=(accepted accepted accepted); SPLIT_OK=([0]=1 [1]=1 [2]=1); [[ -z ${NOOK:-} ]] || unset "SPLIT_OK[$NOOK]"
    read -r -a STATUS <<< "${DSTAT:-A A A}"
    split_diff_ok "${DLIVE:-$main0}" "$@" )
}
good=$(mk "$main0" -- statements/d0.lean d0 100644 proofs/s2.lean p2 100644)
dok "$good" 0 1 || fail "11: the right commit refused"
NOOK=1 dok "$good" 0 1 && fail "11: a file not gated let through"
dok "$(mk "$main0" -- statements/d0.lean d0 100644 proofs/s2.lean p2 100644 .github/workflows/x.yml evil 100644)" 0 1 && fail "11: an extra path let through"
dok "$(mk "$main0" -- statements/d0.lean d0 100644 proofs/s2.lean p2 100644 tools/check.sh evil 100755)" 0 1 && fail "11: an extra tool let through"
dok "$(mk "$main0" -- statements/d0.lean d0 100644 proofs/s2.lean evil 100644)" 0 1 && fail "11: other bytes let through"
dok "$(mk "$main0" -- statements/d0.lean d0 100755 proofs/s2.lean p2 100644)" 0 1 && fail "11: an executable let through"
dok "$(mk "$main0" -- statements/d0.lean d0 100644)" 0 1 && fail "11: a missing file let through"
dok "$(mk "$main0" -- statements/s2.lean d0 100644 proofs/s2.lean p2 100644)" 0 1 && fail "11: a modified file let through"
other=$("${G[@]}" commit-tree "$main0^{tree}" -p "$main0" -m other)
dok "$(mk "$main0" "$other" -- statements/d0.lean d0 100644 proofs/s2.lean p2 100644)" 0 1 && fail "11: two parents let through"
dok "$(mk "$other" -- statements/d0.lean d0 100644 proofs/s2.lean p2 100644)" 0 1 && fail "11: another parent let through"
dok "$(mk "$main0" -- "statements/o'k.lean" ok 100644)" 2 && fail "11: a name outside LAND_RE let through"
dok "$good" && fail "11: no file let through"
# (a proof replacing one on main, status M (r_replace_meta): modified, with the claim's blob; never without M, never a
# statement)
mb=$(mk "$main0" -- proofs/s2.lean old 100644); mbs=$(mk "$main0" -- statements/d0.lean old 100644)
DLIVE=$mb DSTAT="A M A" dok "$(mk "$mb" -- proofs/s2.lean p2 100644)" 1 || fail "11: a gated replacing proof refused"
DLIVE=$mb dok "$(mk "$mb" -- proofs/s2.lean p2 100644)" 1 && fail "11: a replacing proof without status M let through"
DLIVE=$mb DSTAT="A M A" dok "$(mk "$mb" -- proofs/s2.lean evil 100644)" 1 && fail "11: a replacing proof with other bytes let through"
DLIVE=$mbs DSTAT="M A A" dok "$(mk "$mbs" -- statements/d0.lean d0 100644)" 0 && fail "11: a replaced statement let through"
# (and the land job runs it on the commit it pushes, after commit-tree, before the push)
awk '/^land_accepted\(\)/ { f = 1 } f && /commit-tree/ { c = 1 } f && c && /\[\[ \$SPLIT != land \]\] \|\| split_diff_ok "\$LIVE" "\$C" "\$\{LANDED\[@\]\}" \|\| die/ { d = 1 } f && /push -q origin "\$C:refs\/heads\/main"/ { p = 1; if (!d) bad = 1 } END { exit !(d && p && !bad) }' \
  "$here/tools/site_batch.sh" || fail "11: the land job does not check the landing commit before its push"

# 12. batch-pr.yml and rented-lane.yml: the switch, each job's permissions, runner and secrets, what the land job reads.
python3 -I - "$here/.github/workflows/batch-pr.yml" "$here/.github/workflows/test.yml" "$here/.github/workflows/rented-lane.yml" <<'PY' || fail "12: batch-pr.yml or rented-lane.yml"
import json, re, subprocess, sys, yaml
w = yaml.safe_load(open(sys.argv[1])); J = w["jobs"]
R = yaml.safe_load(open(sys.argv[3])); RT = open(sys.argv[3]).read()
def ev(expr, inputs, vars, needs=None):
    e = expr.strip(); assert e.startswith("${{") and e.endswith("}}"), e
    py = e[3:-2].strip().replace("&&", " and ").replace("||", " or ").replace("!(", " not (")
    names = set(re.findall(r"[A-Za-z_][A-Za-z_.]*", re.sub(r"'[^']*'", "", py)))
    assert names <= {"and", "or", "not", "inputs.lane", "vars.RENTED_RUNNER_LABEL", "vars.SITE_LANE_SPLIT", "fromJSON", "format", "toJSON"}, names
    py = py.replace("inputs.lane", "I").replace("vars.RENTED_RUNNER_LABEL", "V").replace("vars.SITE_LANE_SPLIT", "S")
    fmt = lambda f, *a: re.sub(r"\{(\d+)\}", lambda m: str(a[int(m.group(1))]), f)
    return eval(py, {"I": inputs.get("lane", ""), "V": vars.get("RENTED_RUNNER_LABEL", ""), "S": vars.get("SITE_LANE_SPLIT", ""),
                     "fromJSON": json.loads, "toJSON": json.dumps, "format": fmt})
on = {"SITE_LANE_SPLIT": "1", "RENTED_RUNNER_LABEL": "lts-rented"}
# the switch: the split only for a lane's run with both variables; else the batch job, as before
for inp, var, split in (({"lane": "site-0"}, on, True), ({}, on, False), ({"lane": "site-1"}, {"RENTED_RUNNER_LABEL": "x"}, False),
                        ({"lane": "site-0"}, {"SITE_LANE_SPLIT": "1"}, False), ({"lane": "site-0"}, {"SITE_LANE_SPLIT": "true", "RENTED_RUNNER_LABEL": "x"}, False),
                        ({"lane": "site-0"}, {}, False)):
    assert bool(ev(J["batch"]["if"], inp, var)) is (not split) and bool(ev(J["site_claim"]["if"], inp, var)) is split, (inp, var)
assert set(J) == {"batch", "site_claim", "site_renew", "site_land", "site_final"}, set(J)
# every job of batch-pr.yml GitHub-hosted, the batch job included, whatever the variables say
for j in J:
    assert J[j]["runs-on"] == "ubuntu-latest", (j, J[j]["runs-on"])
    assert "environment" not in J[j] and not re.search(r"LEANFAST_SITELANE_|rented-check", json.dumps(J[j])), j
SHA_PIN = re.compile(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_./-]+@[0-9a-f]{40}$")
def uses(job): return [s["uses"] for s in job["steps"] if "uses" in s]
for j in ("site_claim", "site_renew", "site_land", "site_final"):
    assert all(SHA_PIN.match(u) for u in uses(J[j])), (j, uses(J[j]))
# the claim job: hosted; the claim, its digest, its id, its receipts and the correlation id as outputs; the work run
# dispatched on rented-lane with exactly those inputs; the claim given back from its outputs on a failure or a cancel
cl = J["site_claim"]; ct = json.dumps(cl)
assert cl["permissions"] == {"contents": "read", "pull-requests": "read", "id-token": "write", "actions": "write"}, cl["permissions"]
for k in ("claimed", "work", "claim", "sha256", "claimed_at", "receipts", "needloc", "landed", "correlation"):
    assert cl["outputs"][k] == "${{ steps.claim.outputs.%s }}" % k, k
assert set(re.findall(r"secrets\.([A-Za-z0-9_]+)", ct)) == {"LEANFAST_KEY_ID", "LEANFAST_SECRET"}
st = {s.get("name"): s for s in cl["steps"]}
assert "SITE_SPLIT=claim" in st["Claim"]["run"] and st["Claim"]["id"] == "claim"
assert 'correlation=$GITHUB_RUN_ID-$GITHUB_RUN_ATTEMPT-$c' in st["Claim"]["run"]
d = st["The work run (rented-lane.yml, on the rented runner)"]
assert d["if"] == "${{ steps.claim.outputs.work == '1' }}" and d["env"]["SHA"] == "${{ steps.claim.outputs.sha256 }}" and d["env"]["CORR"] == "${{ steps.claim.outputs.correlation }}", d
assert re.search(r'gh workflow run rented-lane\.yml -R "\$REPO" --ref rented-lane -f claim_sha256="\$SHA" -f claim_run_id="\$GITHUB_RUN_ID" -f correlation_id="\$CORR"', d["run"]), d["run"]
gb = st["Give the claim back (this job failed or was cancelled after its claim)"]
assert gb["if"] == "${{ failure() || cancelled() }}" and "SITE_SPLIT=release" in gb["run"] and '"$D/acquired"' in gb["run"], gb
assert 'SITE_SPLIT_ACQUIRED="$D/acquired"' in [s for s in cl["steps"] if s.get("id") == "claim"][0]["run"]
# no cache saved by any split job; the claim job only restores the open-batch map
for j in ("site_claim", "site_renew", "site_land", "site_final"):
    assert not any("cache/save" in u or re.match(r"actions/cache@", u) for u in uses(J[j])), j
assert [u.split("@")[0] for u in uses(cl)] == ["actions/checkout", "actions/cache/restore", "actions/upload-artifact"], uses(cl)
# the renew job: by the claim id alone (no artifact), until site-land and site-final have ended
rn = J["site_renew"]
assert rn["permissions"] == {"contents": "read", "actions": "read", "id-token": "write"}, rn["permissions"]
rnr = "\n".join(s.get("run", "") for s in rn["steps"])
assert [u.split("@")[0] for u in uses(rn)] == ["actions/checkout"] and 'SITE_SPLIT_WATCH="site-land site-final"' in rnr, rnr
assert rn["if"] == "${{ needs.site_claim.outputs.work == '1' }}" and 'SITE_SPLIT_CLAIM_ID="$CLAIM_ID"' in rnr, rnr
# the land job: after the claim job succeeded (no cancel); downloads claim.json from this run only; finds the work run
# and its artifact itself (tools/site_split.sh: the API, its own token); gives back from the claim job's outputs
ld = J["site_land"]; lt = json.dumps(ld)
assert ld["name"] == "site-land" and ld["needs"] == "site_claim" and ld["permissions"] == {"contents": "write", "id-token": "write", "actions": "write"}, ld
assert ld["if"] == "${{ !cancelled() && needs.site_claim.result == 'success' && (needs.site_claim.outputs.claimed == '1' || needs.site_claim.outputs.work == '0') }}", ld["if"]
# (a claim that got nothing: work=0, so site-land runs and starts the lane's next run, empties counted)
clr = [s for s in J["site_claim"]["steps"] if s.get("id") == "claim"][0]["run"]
assert "if (( rc == 0 )) && ! grep -qE '^(work|emptynote)=' \"$SITE_SPLIT_OUT\" 2> /dev/null; then printf 'claimed=0\\nwork=0\\n' >> \"$GITHUB_OUTPUT\"; fi" in clr, clr
# (the tries' time gate, read once as "more": no other try without it, after an emptynote answer or a plain empty one)
assert "more=0; (( try < 4 && $(date +%s) + 300 + 55 * 60 <= CLAIM_T0 + 100 * 60 )) && more=1" in clr and cl["timeout-minutes"] == 100, clr
assert "--single-branch --branch main --no-tags --filter=blob:none --no-checkout" in st["Main with history, for the rules"]["run"]
assert "::warning title=Unconfirmed site claim::" in clr
assert "if (( ! more )); then echo" in clr and "(( more )) || break" in clr, clr
assert '"$SITE_SPLIT_OUT" || (( $? == 1 )); } >> "$GITHUB_OUTPUT"' in clr and '"$GITHUB_OUTPUT" || true' not in clr, clr
assert cl["steps"][0]["run"] == 'echo "CLAIM_T0=$(date +%s)" >> "$GITHUB_ENV"', cl["steps"][0]
dl = [s for s in ld["steps"] if str(s.get("uses", "")).startswith("actions/download-artifact@")]
assert [s["with"] for s in dl] == [{"name": "site-claim", "path": "${{ runner.temp }}/split/claim"}], dl
assert "bundle" not in lt and not re.search(r"fetch(?!-depth)", lt) and "run-id" not in lt and "site-result" not in lt
step = [s for s in ld["steps"] if s.get("name") == "Land, report and credit"][0]
for k, v in (("SHA", "sha256"), ("CLAIM_ID", "claim"), ("RECEIPTS", "receipts"), ("NEEDLOC", "needloc"), ("CORR", "correlation"), ("LANDED", "landed")):
    assert step["env"][k] == "${{ needs.site_claim.outputs.%s }}" % v, k
assert 'SITE_SPLIT_LANDED="$LANDED"' in step["run"], step["run"]
assert ld["steps"][0]["run"] == 'echo "LAND_T0=$(date +%s)" >> "$GITHUB_ENV"' and "SITE_DEADLINE=$(( LAND_T0 + 230 * 60 ))" in step["run"]
assert step["id"] == "land" and "SITE_DEADLINE=" in step["run"] and "SITE_SPLIT_CORRELATION=\"$CORR\"" in step["run"]
assert "upload-artifact" not in lt
assert set(re.findall(r"secrets\.([A-Za-z0-9_]+)", lt)) == {"LEANFAST_KEY_ID", "LEANFAST_SECRET"}, re.findall(r"secrets\.\w+", lt)
assert step["env"]["LEANFAST_KEY_ID"] == "${{ secrets.LEANFAST_KEY_ID }}" and step["env"]["LEANFAST_SECRET"] == "${{ secrets.LEANFAST_SECRET }}", step["env"]
again = [s for s in ld["steps"] if s.get("name") == "Start this lane again"][0]
assert again["if"] == "${{ !cancelled() && (needs.site_claim.outputs.work == '0' || (steps.land.outcome == 'success' && steps.land.outputs.work == 'success' && steps.land.outputs.progress == '1')) }}", again["if"]
assert "(( n >= 3 ))" in again["run"] and '-f empties="$n"' in again["run"]
# (the land job never runs anything of the rented runner's: main's tools from its own checkout of main, run as
# tools/<script>; the download goes to runner.temp, apart from it, and is named to the tools only as data,
# SITE_SPLIT_CLAIM: never sourced, run, evaluated, made executable or used as a directory)
co = [s for s in ld["steps"] if str(s.get("uses", "")).startswith("actions/checkout")]
assert len(co) == 1 and ld["steps"][1] is co[0] and co[0]["with"]["ref"] == "main" and co[0]["with"]["persist-credentials"] is False, co
for s in ld["steps"]:
    assert "working-directory" not in s and "shell" not in s, s
    assert set(s) <= {"name", "uses", "with", "if", "env", "run", "continue-on-error", "id"}, s
    if "uses" in s:
        assert s["uses"].split("@")[0] in ("actions/checkout", "actions/download-artifact"), s["uses"]
        continue
    r = s.get("run", "")
    data = r.replace('SITE_SPLIT_CLAIM="$D/claim/claim.json"', "")
    assert "$D/claim" not in data and "split/claim" not in data and "result" not in data.replace('"$D/land.out"', ""), r
    assert not re.search(r"(^|[;&|(\s])(source|eval|exec|\.|chmod|python3?|node|sh|zsh)\s", r), r
    assert re.findall(r"\bbash\b[^\n]*", r) in ([], ["bash tools/site_batch.sh || rc=$?"]), re.findall(r"\bbash\b[^\n]*", r)
    assert not re.search(r"\$\{?\{?\s*(steps|needs)\.[^}]*outputs\.[^}]*\}\}[^\n]*\|\s*(bash|sh)", r), r
# the final job: after a failure or a cancel, the claim given back from the claim job's outputs (no artifact, no key)
fn = J["site_final"]; ft = json.dumps(fn)
assert fn["name"] == "site-final" and fn["needs"] == ["site_claim", "site_land"] and fn["permissions"] == {"contents": "read", "id-token": "write"}, fn
assert fn["if"] == "${{ (failure() || cancelled()) && needs.site_claim.outputs.work == '1' }}", fn["if"]
assert "SITE_SPLIT=release" in ft and "secrets." not in ft and "download-artifact" not in ft
# rented-lane.yml: dispatched only, on rented-lane, its run named by the correlation id; one job, actions: read only, the
# environment rented-check, the rented label; no cache, no token but the read one for site-claim, no key but its own
on_ = R.get(True, R.get("on"))
assert on_ == {"workflow_dispatch": {"inputs": {k: on_["workflow_dispatch"]["inputs"][k] for k in ("claim_sha256", "claim_run_id", "correlation_id")}}}, on_
assert all(v.get("required") is True for v in on_["workflow_dispatch"]["inputs"].values())
assert R["run-name"] == "rented-lane ${{ inputs.correlation_id }}" and R["permissions"] == {"actions": "read"}, (R["run-name"], R["permissions"])
assert set(R["jobs"]) == {"work"}, set(R["jobs"])
wk = R["jobs"]["work"]; t = json.dumps(wk)
assert wk["name"] == "site-work" and wk["permissions"] == {"actions": "read"} and wk["environment"] == "rented-check", wk
assert ev(wk["runs-on"], {}, on) == ["self-hosted", "lts-rented"], wk["runs-on"]
assert set(re.findall(r"secrets\.([A-Za-z0-9_]+)", t)) == {"LEANFAST_SITELANE_KEY_ID", "LEANFAST_SITELANE_SECRET"}, re.findall(r"secrets\.\w+", t)
assert t.count("github.token") == 1 and "cache" not in RT.replace("its runs never share main's cache scope", "").lower().replace("no cache", "").replace("main's caches", "").replace("cache scope", "").replace("cache at all", ""), "a cache or a token in rented-lane.yml"
for bad in ("id-token", "GH_TOKEN", "ACTIONS_ID_TOKEN", "WRITER", "DATABASE", "MERGER", "PRIVATE_KEY", "APP_ID", "APP_KEY", "persist-credentials", "actions/checkout", "git push", "SITE_OIDC", "contents:", "LEANFAST_KEY_ID }}"):
    assert bad.lower() not in t.lower(), bad
assert [u.split("@")[0] for u in uses(wk)] == ["actions/download-artifact", "actions/upload-artifact"] and all(SHA_PIN.match(u) for u in uses(wk)), uses(wk)
dw = [s for s in wk["steps"] if "download-artifact" in s.get("uses", "")][0]["with"]
assert dw == {"name": "site-claim", "path": "${{ runner.temp }}/split/claim", "run-id": "${{ inputs.claim_run_id }}", "repository": "${{ github.repository }}", "github-token": "${{ github.token }}"}, dw
up = [s for s in wk["steps"] if "upload-artifact" in s.get("uses", "")][0]["with"]
assert up["name"] == "site-result" and up["path"].endswith("/split/result.json"), up
run = [s for s in wk["steps"] if s.get("name") == "The claim's checks on the checking server"][0]
assert run["env"]["SHA"] == "${{ inputs.claim_sha256 }}" and "SITE_SPLIT=work" in run["run"], run
# (the inputs reach a script only through env, checked first; never interpolated into one)
for s in wk["steps"]:
    assert "${{ inputs." not in s.get("run", ""), s
# the guard: a dispatch of this file on rented-lane of this repository only; the inputs a claim's
g = wk["steps"][0]; gi = wk["steps"][1]
assert g["name"] == "Rented runner, a dispatch on rented-lane only" and "if" not in g and gi["name"] == "The dispatch's inputs", (g, gi)
WR = "lefttosolve2/open-math-agents/.github/workflows/rented-lane.yml@refs/heads/rented-lane"
def runs(step, **env): return subprocess.run(["bash", "-c", step["run"]], env=dict(env, PATH="/usr/bin:/bin"), capture_output=True).returncode
ok = dict(EVENT="workflow_dispatch", REF="refs/heads/rented-lane", REPOSITORY="lefttosolve2/open-math-agents", WORKFLOW_REF=WR)
assert runs(g, **ok) == 0
for k, v in (("EVENT", "push"), ("EVENT", "schedule"), ("REF", "refs/heads/main"), ("REPOSITORY", "x/open-math-agents"),
             ("WORKFLOW_REF", WR.replace("rented-lane.yml", "batch-pr.yml")), ("WORKFLOW_REF", WR.replace("refs/heads/rented-lane", "refs/heads/main"))):
    assert runs(g, **dict(ok, **{k: v})) == 1, (k, v)
okin = dict(SHA="a" * 64, RUN="77", CORR="77-1-c202612071117191817719985")
assert runs(gi, **okin) == 0
for k, v in (("SHA", "a" * 63), ("RUN", "77; true"), ("CORR", "78-1-c202612071117191817719985"), ("CORR", "77-1-c1"), ("CORR", "77-1-c202612071117191817719985 x")):
    assert runs(gi, **dict(okin, **{k: v})) == 1, (k, v)
# CI runs this script
assert "bash tests/test_site_lane_split.sh" in open(sys.argv[2]).read()
PY

# 12b. The land job's tools never run what the downloads hold: claim.json (SITE_SPLIT_CLAIM) and the work run's
# result.json are named only in tools/site_split.sh, and its functions that read them (split_load, split_restore,
# split_batches, split_gate) pass them only to jq, stat, sha256sum (split_sha) and file tests; the artifact
# (split_fetch_result) is only listed and read by unzip (-Z, -Z1, -p: never unpacked to a directory) into files of its
# own naming, under a directory it removes and makes itself; no tool of the split evaluates anything, and each sources
# only main's own tools, by their fixed paths. (Comments are cut by a scanner that knows quotes and ${...}: a " #"
# inside a string or an expansion hides no code)
python3 -I - "$here/tools" <<'PY' || fail "12b: the land job's tools could run what the downloads hold"
import re, sys, os
T = sys.argv[1]
def code_lines(text):
    """text without its comments, line by line: a # starts one only outside quotes and ${...}, at a word's start"""
    out, q, depth, k, cur, comment = [], None, 0, 0, [], False
    while k < len(text):
        ch = text[k]
        if ch == "\n":
            out.append("".join(cur)); cur = []; comment = False; k += 1; continue
        if comment:
            k += 1; continue
        if q == "'":
            if ch == "'": q = None
        elif ch == "\\" and k + 1 < len(text) and text[k + 1] != "\n":
            cur.append(ch); k += 1; ch = text[k]
        elif q == '"':
            if ch == '"': q = None
        elif ch in "'\"": q = ch
        elif text.startswith("${", k): depth += 1; cur.append("$"); k += 1; ch = "{"
        elif ch == "}" and depth: depth -= 1
        elif ch == "#" and not depth and (k == 0 or text[k - 1] in " \t\n;|&("):
            comment = True; k += 1; continue
        cur.append(ch); k += 1
    out.append("".join(cur))
    return out
# (the scanner itself)
assert code_lines('a=1 # x; eval y\nb="c # d"; eval z\ne=${f// #/}; eval w\ng=${#h[@]} # i') == ["a=1 ", 'b="c # d"; eval z', "e=${f// #/}; eval w", "g=${#h[@]} "]
src = {n: open(os.path.join(T, n)).read() for n in ("site_split.sh", "site_batch.sh", "site_batch_remote.sh", "batch_lib.sh")}
for n, t in src.items():
    for l in code_lines(t):
        assert not re.search(r"(^|[;&|({\s])eval\s", l), (n, l)
        for m in re.finditer(r"\bsource\s+(\S+)|(?:^|[;&|]|\b(?:then|do|else))\s*\.\s+(\S+)", l):
            assert re.fullmatch(r'"\$ROOT/tools/[a-z_]+\.sh"', m.group(1) or m.group(2)), (n, l)
        if n != "site_split.sh":
            assert "SITE_SPLIT_CLAIM" not in l and "SITE_SPLIT_RESULT" not in l and "split.result" not in l, (n, l)
t = src["site_split.sh"]
def body(f):
    m = re.search(r"^%s\(\) \{\n(.*?)^\}" % f, t, re.S | re.M); assert m, f; return m.group(1)
ok_use = re.compile(r"""(\bjq\b|\bstat -c %s --|\bsplit_sha\b|\bsplit_batches\b)[^|;]*"\$(f|rf|SITE_SPLIT_CLAIM)"|'\s+"\$(f|rf|SITE_SPLIT_CLAIM)"|\[\[ [^]]*\$(f|rf)\b""")
for f in ("split_load", "split_restore", "split_batches", "split_gate", "split_fetch_result"):
    b = body(f)
    assert not re.search(r"\b(source|eval|exec|bash|sh -c|python3?|node|chmod|cd|tar|cpio|7z)\b|\$\(<|(^|[;&|]\s*)\.\s", b), f
    for l in code_lines(b.replace("\\\n", " ")):   # (a command continued on the next line: one line)
        if f == "split_fetch_result":
            # (unzip only lists (-Z, -Z1) or prints (-p) a member; rm -rf only of its own directory, $BC checked first)
            for m in re.finditer(r"\bunzip\s+(\S+)", l):
                assert m.group(1) in ("-Z1", "-Z", "-p"), (f, l)
            if re.search(r"\brm\s+-[a-z]*r", l):
                assert l.strip().startswith('rm -rf -- "$d"; mkdir -p -- "$d"'), (f, l)
            continue
        if re.search(r"\$\{?(f|rf)\b|\$SITE_SPLIT_(CLAIM|RESULT)", l) and not re.search(r"^\s*local ", l):
            assert ok_use.search(l), (f, l)
            assert not re.search(r'(^|[;&|]\s*|\$\()\s*"?\$\{?(f|rf|SITE_SPLIT_CLAIM|SITE_SPLIT_RESULT)\b', l), (f, l)
b = body("split_fetch_result")
assert 'local d="$BC/split.result"' in b and '[[ $SPLIT_WORK_RUN =~ ^[0-9]{1,20}$ && -n $BC && $BC == /* ]] || return 1' in b, "split_fetch_result's directory"
PY

# --- cases as functions (case 18 runs each again against a mutated copy of the tools) -------------------------------
# a claim of f1 (a new statement) and p-s2, landed whole: the land job's own budget (LAND_SECONDS 3000, under
# SITE_CHECK_MAX) is enough
case_basic() {
  forged ""; run_land
  (( RC == 0 )) || fail "basic: rc $RC $(tail -3 "$fx/err.land")"
  only_landed basic proofs/s2.lean p-s2 statements/f1.lean f1
}
# 2c. A receipt the claim job found landed earlier (its landing on main, from a claim that held it) that the claim no
# longer holds when the land job starts: neither reported nor credited; the other file as usual
case_gone_credit() {
  local old c w; old=$(cid 7200 999)
  setup
  printf 'g1' > "$fx/seed/statements/g1.lean"; git -C "$fx/seed" add -A
  GIT_AUTHOR_NAME="github-actions[bot]" GIT_AUTHOR_EMAIL="41898282+github-actions[bot]@users.noreply.github.com" \
    GIT_COMMITTER_NAME="github-actions[bot]" GIT_COMMITTER_EMAIL="41898282+github-actions[bot]@users.noreply.github.com" \
    git -C "$fx/seed" commit -qm "[site] 1 files (claim $old)" -m "Receipt: 26 statements/g1.lean alice"
  git -C "$fx/seed" push -q "file://$fx/origin.git" main; main0=$(main_now)
  for w in claim work land; do git -C "$fx/ws-$w" fetch -q origin main 2>/dev/null; git -C "$fx/ws-$w" checkout -q --detach FETCH_HEAD 2>/dev/null; done
  CLAIMS_EXTRA=$old claim <<< $'26 statements/g1.lean alice g1\n27 statements/g2.lean bob g2'
  run_claim; c=$(git --git-dir="$fx/origin.git" rev-parse main)
  jq -e --arg c "$c" '.state[0].verdict == "accepted" and .state[0].landedAt == $c' "$fx/claim.json" > /dev/null || fail "2c: not found landed earlier: $(jq -c '.state[0]' "$fx/claim.json")"
  run_work
  echo '[27]' > "$MOCK_SITE/held.json"
  run_land
  (( RC == 0 )) && [[ $(nrep 26) == 0 && $(reported 27) == landed* ]] || fail "2c: rc $RC, 26 reported $(nrep 26) times, 27 $(reported 27)"
  [[ $(jq -r .seq "$MOCK_SITE/credits.log" 2>/dev/null | tr '\n' ' ') == "27 " ]] || fail "2c: credit $(cat "$MOCK_SITE/credits.log" 2>/dev/null)"
}
# 5q. The batches the land job takes (split_batch_ok): every job in one a file of this claim named under it, at its path
# and with its bytes, each once, 40 at most, tried no shorter than the lane. Each case below: none of the batch's jobs
# used, its files back keeping their place; the rest as usual.
case_bytes() {   # other bytes under 51's id and path
  forged ""
  EVB=$(evil_batch s51 statements/f1.lean "evil")
  forge ".batches[\"51\"] = \"$EVB\""; run_land
  keeps bytes 51; grep -q 'about other bytes than the claim' "$fx/err.land" || fail "bytes: not said"
  only_landed bytes proofs/s2.lean p-s2
}
case_cap45() {   # 45 of the claim's files, their very bytes, in one batch the rented runner made itself: over 40
  local n more="" s
  setup
  for n in $(seq 1 45); do echo "$(( 600 + n )) statements/w$n.lean alice w$n"; done | claim
  run_claim; run_work
  for n in $(seq 2 45); do more+=$(printf 's%s\tstatements/w%s.lean\tw%s' $(( 600 + n )) "$n" "$n")$'\n'; done
  EVB=$(EVIL_MORE=$more evil_batch s601 statements/w1.lean w1)
  forge ".batches = ([range(601; 646) | {key: tostring, value: \"$EVB\"}] | from_entries)"; run_land
  (( RC == 0 )) || fail "cap45: rc $RC $(tail -3 "$fx/err.land")"
  nothing_landed cap45; grep -q 'it has 45 jobs, over 40' "$fx/err.land" || fail "cap45: not said: $(grep "batch $EVB" "$fx/err.land" | head -2)"
  for s in 601 623 645; do keeps cap45 "$s"; done
}
case_dup() {   # 51 twice in one batch, both its very bytes ("the first of several" is never taken)
  forged ""
  EVB=$(EVIL_MORE=$'s51\tstatements/f1.lean\tf1' evil_batch s51 statements/f1.lean f1)
  forge ".batches[\"51\"] = \"$EVB\""; run_land
  keeps dup 51; only_landed dup proofs/s2.lean p-s2
  grep -q 'a receipt is in it more than once' "$fx/err.land" || fail "dup: not said"
}
case_alien() {   # 51's very bytes, with a job of no receipt of this claim
  forged ""
  EVB=$(EVIL_MORE=$'s999\tstatements/zz.lean\tzz' evil_batch s51 statements/f1.lean f1)
  forge ".batches[\"51\"] = \"$EVB\""; run_land
  keeps alien 51; only_landed alien proofs/s2.lean p-s2
  grep -q "a job in it is not one of this claim's files" "$fx/err.land" || fail "alien: not said"
  # (a batch-mate that is another receipt of this claim, its very bytes: the batch is usable; 52's job there is never
  # taken for 52, whose own batch result.json names)
  forged ""
  EVB=$(EVIL_MORE=$'s52\tproofs/s2.lean\tp-s2' evil_batch s51 statements/f1.lean f1)
  forge ".batches[\"51\"] = \"$EVB\""; run_land
  only_landed alien2 proofs/s2.lean p-s2 statements/f1.lean f1
  grep -q "proofs/s2.lean (receipt 52): batch $B51, looked up" "$fx/err.land" || fail "alien2: 52 not from its own batch"
}
case_shorttry() {   # 51 (rejectme) checked in a batch the rented runner sent with a try timeout of 300 s: not used, never
  # a rejection; a batch whose view names no try timeout: not used either (lts-api always names it)
  forged "" rejectme
  EVB=$(evil_batch s51 statements/f1.lean rejectme "$main0" 300)
  forge ".batches[\"51\"] = \"$EVB\""; run_land
  keeps shorttry 51; grep -q "its try timeout, 300 s, is under the lane's 1800 s" "$fx/err.land" || fail "shorttry: not said"
  forged "" rejectme
  : > "$MOCK_LF/notry"; EVB=$(evil_batch s51 statements/f1.lean rejectme "$main0" 300)
  forge ".batches[\"51\"] = \"$EVB\""; run_land
  keeps "shorttry (not named)" 51; grep -q "it names no try timeout" "$fx/err.land" || fail "shorttry (not named): not said"; rm -f "$MOCK_LF/notry"
}
# 13. The week rule: a receipt received 10 days ago and first claimed 9 days ago (its week used). What the rented runner
# could cause is never the author's: a check at an older main of its choosing, a job cancelled before it started, a
# job that ran and ended with no verdict: each back keeping its place, never rejected ("waited a week"), never a
# runnerFault or a slow flag
case_week() {
  local old
  setup
  echo "zz" > "$fx/seed/statements/zz.lean"; git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm zz; git -C "$fx/seed" push -q "file://$fx/origin.git" main
  old=$main0; main0=$(main_now)
  for w in claim work land; do git -C "$fx/ws-$w" fetch -q origin main 2>/dev/null; git -C "$fx/ws-$w" checkout -q --detach FETCH_HEAD 2>/dev/null; done
  AGED=1 claim <<< $'51 statements/f1.lean alice f1\n52 statements/w2.lean bob noverdict\n53 statements/w3.lean carol ranempty'
  run_claim; run_work
  EVB=$(evil_batch s51 statements/f1.lean f1 "$old")
  forge ".batches[\"51\"] = \"$EVB\""; run_land
  (( RC == 0 )) || fail "week: rc $RC $(tail -3 "$fx/err.land")"
  nothing_landed week
  [[ $(reported 51) == "defer the checking server checked it against an older main than this claim needs ($old): checked again" ]] || fail "week: 51 $(reported 51)"
  [[ $(reported 52) == "defer the checking server did not run its check (cancelled): tried again" ]] || fail "week: 52 $(reported 52)"
  [[ $(reported 53) == defer* ]] || fail "week: 53 $(reported 53)"
  ! jq -e 'select(.outcome != "defer" or .keep or .slow or .runnerFault or .needsLocal)' "$MOCK_SITE/reports.log" > /dev/null || fail "week: $(cat "$MOCK_SITE/reports.log")"
  # (each of those the box's possible doing: no progress, so the lane does not start again on them)
  ! grep -qxF progress=1 "$fx/land.out" 2>/dev/null || fail "week: progress said for cancels and old commits"
  # (13c: the server's real accept, at a newer main of the rented runner's choosing, where the proof's statement
  # changed after the claim began (plan(): r_ctx_same) and, in the same claim, a proof whose statement in this claim
  # went back (its prerequisite waits): never the week rule either, back keeping its place)
  setup
  AGED=1 claim <<< $'51 statements/f1.lean alice f1\n52 proofs/s2.lean bob p-s2\n53/s51 proofs/f1.lean alice p-f1'
  run_claim; run_work
  echo "s2, restated" > "$fx/seed/statements/s2.lean"; git -C "$fx/seed" commit -qam "s2 restated"; git -C "$fx/seed" push -q "file://$fx/origin.git" main
  main0=$(main_now)
  EVB=$(evil_batch s52 proofs/s2.lean p-s2 "$main0")
  forge ".batches[\"52\"] = \"$EVB\" | del(.batches[\"51\"])"; run_land
  (( RC == 0 )) || fail "week (13c): rc $RC $(tail -3 "$fx/err.land")"
  nothing_landed "week (13c)"
  [[ $(reported 52) == "defer a prerequisite of it reached main after this claim began (the checking server saw it): checked again" ]] || fail "week (13c): 52 $(reported 52)"
  [[ $(reported 53) == defer* ]] || fail "week (13c): 53 $(reported 53)"
  ! jq -e 'select(.outcome != "defer" or .keep or .slow or .runnerFault or .needsLocal)' "$MOCK_SITE/reports.log" > /dev/null || fail "week (13c): $(cat "$MOCK_SITE/reports.log")"
  # (an accept the landing's own rules hand back (plan): no progress either)
  ! grep -qxF progress=1 "$fx/land.out" 2>/dev/null || fail "week (13c): progress said for an accept handed back"
}
# 13b. ... and once 3 earlier claims have held the receipt, back for a hosted runner (needsLocal), not left to the
# rented runner again: a job cancelled before it started, a file with no batch named for it
case_boxn() {
  setup
  PRIOR=3 claim <<< $'51 statements/f1.lean alice f1\n52 statements/w2.lean bob noverdict'
  run_claim; run_work
  forge 'del(.batches["51"])'; run_land
  (( RC == 0 )) || fail "boxn: rc $RC $(tail -3 "$fx/err.land")"
  for q in 51 52; do
    jq -e --argjson s "$q" 'select(.seq == $s) | .outcome == "defer" and .needsLocal == true and (.reason | startswith("needs hosted runner: ") and test("held by 3 claims before"))' \
      "$MOCK_SITE/reports.log" > /dev/null || fail "boxn: $q $(reported "$q")"
  done
}
# 14. The work run, found only through the API: none named for this claim, two, one on another branch, of another event
# or of another workflow, another claim's correlation id, one still running at its time (then cancelled): none used,
# every file back keeping its place. The artifact: none, two, two members, another member only, over its size: not read.
case_runs() {
  local v
  for v in none two branch event path corr running; do
    forged ""
    case $v in
      none) runs < /dev/null ;;
      two) { wrun success completed; wrun success completed rented-lane workflow_dispatch 9002; } | runs ;;
      branch) wrun success completed main | runs ;;
      event) wrun success completed rented-lane push | runs ;;
      path) wrun success completed rented-lane workflow_dispatch 9001 .github/workflows/batch-pr.yml | runs ;;
      corr) wrun success | runs ;;
      running) wrun "" in_progress | runs ;;
    esac
    if [[ $v == corr ]]; then KEEPRUNS=1 LCORR="77-1-c20260101000000123" run_land
    elif [[ $v == running ]]; then KEEPRUNS=1 LAND_SECONDS=905 SITE_SPLIT_LAND_MIN=900 run_land
    else KEEPRUNS=1 SITE_SPLIT_FIND_SECONDS=1 run_land; fi
    (( RC == 0 )) || fail "runs ($v): rc $RC $(tail -3 "$fx/err.land")"
    nothing_landed "runs ($v)"; keeps "runs ($v)" 51 52
    [[ $v != running ]] || grep -q 'actions/runs/9001/cancel' "$fx/cancels" 2>/dev/null || fail "runs (running): not cancelled"
    [[ $v == running ]] || [[ ! -e $fx/cancels ]] || fail "runs ($v): a run cancelled"
  done
}
case_art() {
  local v
  for v in none two members other big; do
    forged ""; art
    case $v in
      none) echo '{"total_count": 0, "artifacts": []}' > "$fx/arts.json" ;;
      two) jq -c '.artifacts += [.artifacts[0] | .id = 6]' "$fx/arts.json" > "$fx/a.j" && mv "$fx/a.j" "$fx/arts.json" ;;
      members) echo x > "$fx/zip/more.json"; (cd "$fx/zip" && zip -q "$fx/art.zip" more.json) ;;
      other) (cd "$fx/zip" && mv result.json other.json && rm -f "$fx/art.zip" && zip -q "$fx/art.zip" other.json) ;;
      big) head -c 400000 /dev/urandom > "$fx/zip/result.json"; (cd "$fx/zip" && rm -f "$fx/art.zip" && zip -q "$fx/art.zip" result.json) ;;
    esac
    KEEPART=1 run_land
    (( RC == 0 )) || fail "art ($v): rc $RC $(tail -3 "$fx/err.land")"
    nothing_landed "art ($v)"; keeps "art ($v)" 51 52
    # (a work run that "succeeded" with nothing usable: no progress, so the lane does not start again at once)
    ! grep -qxF progress=1 "$fx/land.out" 2>/dev/null || fail "art ($v): progress said for an unusable result"
  done
}
# 15. The land job's own budget: a deadline nearer than SITE_SPLIT_LAND_MIN once the work run has ended: nothing looked up,
# every file back keeping its place. The checking server not set up for it (SITE_REMOTE_WAVES=0, no LEANFAST_URL): the
# same, never exit 9 (the claim would lapse)
case_noremote() {
  forged ""; LAND_SECONDS=600 run_land
  (( RC == 0 )) && grep -q "the job's deadline is too near" "$fx/err.land" || fail "notime: rc $RC $(tail -2 "$fx/err.land")"
  nothing_landed notime; keeps notime 51 52
  forged ""; SITE_REMOTE_WAVES=0 run_land
  (( RC == 0 )) || fail "noremote: rc $RC $(tail -2 "$fx/err.land")"
  nothing_landed noremote; keeps noremote 51 52
  forged ""; LEANFAST_URL="" run_land
  (( RC == 0 )) || fail "nourl: rc $RC $(tail -2 "$fx/err.land")"
  nothing_landed nourl; keeps nourl 51 52
}
# 16. A land job that pushed and could not report (its report lost): a rerun finds this claim's landing on main, reports
# it landed (that commit) and credits it; nothing landed twice
case_rerun() {
  local m
  forged ""; echo 20 > "$MOCK_SITE/report503"; run_land; rm -f "$MOCK_SITE/report503"   # (every try of its report lost)
  : > "$MOCK_SITE/nodetail"   # (an older site: no detail in the renewal)
  (( RC != 0 )) && [[ ! -s $MOCK_SITE/reports.log ]] || fail "rerun: the first land job: rc $RC, reports $(cat "$MOCK_SITE/reports.log" 2>/dev/null)"
  m=$(main_now); only_landed rerun proofs/s2.lean p-s2 statements/f1.lean f1
  # (then site_final, as after that land job's failure: the receipts this claim landed are left held, never deferred,
  # so the rerun still finds them held and reports them landed)
  RC=0; WS="$fx/ws-claim" BC="$fx/bc-rel" SITE_SPLIT=release SITE_SPLIT_CLAIM_ID="$CL" SITE_SPLIT_RECEIPTS="$RCPTS" SITE_SPLIT_NEEDLOC="$NLOC" \
    SITE_SPLIT_MAIN_URL="file://$fx/origin.git" LEANFAST_URL="" LEANFAST_KEY_ID="" LEANFAST_SECRET="" sb > /dev/null 2> "$fx/err.rel" || RC=$?
  (( RC == 0 )) && [[ ! -s $MOCK_SITE/reports.log ]] && (( $(grep -c 'landed already: left held' "$fx/err.rel") == 2 )) ||
    fail "rerun: site_final after the push: rc $RC, reports $(cat "$MOCK_SITE/reports.log" 2>/dev/null) $(tail -3 "$fx/err.rel")"
  rm -f "$MOCK_SITE/credits.log"; run_land
  (( RC == 0 )) && [[ $(main_now) == "$m" && $(reported 51) == "landed $m" && $(reported 52) == "landed $m" ]] || fail "rerun: rc $RC, $(reported 51) / $(reported 52), main $(main_now) (was $m)"
  [[ $(jq -r .seq "$MOCK_SITE/credits.log" 2>/dev/null | sort | tr '\n' ' ') == "51 52 " ]] || fail "rerun: credit $(cat "$MOCK_SITE/credits.log" 2>/dev/null)"
}
# (the same with the site's detail: site_final checks the landing on main (path, bytes, a claim that held it) and reports
# both landed at once, their credit owed; nothing deferred)
case_rerun_detail() {
  local m
  forged ""; echo 20 > "$MOCK_SITE/report503"; run_land; rm -f "$MOCK_SITE/report503"
  m=$(main_now); only_landed rerun_detail proofs/s2.lean p-s2 statements/f1.lean f1
  RC=0; WS="$fx/ws-claim" BC="$fx/bc-rel" SITE_SPLIT=release SITE_SPLIT_CLAIM_ID="$CL" SITE_SPLIT_RECEIPTS="$RCPTS" SITE_SPLIT_NEEDLOC="$NLOC" \
    SITE_SPLIT_MAIN_URL="file://$fx/origin.git" LEANFAST_URL="" LEANFAST_KEY_ID="" LEANFAST_SECRET="" sb > /dev/null 2> "$fx/err.rel" || RC=$?
  (( RC == 0 )) && [[ $(reported 51) == "landed $m" && $(reported 52) == "landed $m" ]] && ! jq -e 'select(.outcome == "defer" and (.seq == 51 or .seq == 52))' "$MOCK_SITE/reports.log" > /dev/null ||
    fail "rerun_detail: rc $RC, reports $(cat "$MOCK_SITE/reports.log" 2>/dev/null) $(tail -3 "$fx/err.rel")"
}
# 16b. A partial landing (only 51's file on main by this claim, its report lost): the rerun reports 51 landed and still
# takes 52 from the very batch the two share (51 stays a batch-mate: the batch is not refused for it), and lands it
case_partial() {
  local m p msg
  forged ""; echo 20 > "$MOCK_SITE/report503"; run_land; rm -f "$MOCK_SITE/report503"
  m=$(main_now)
  # (main rewritten to this claim's landing of 51 alone: its tree is main0's and f1's blob, its message 51's Receipt: line)
  git clone -q "file://$fx/origin.git" "$fx/partial" 2>/dev/null
  git -C "$fx/partial" checkout -q "$main0"
  mkdir -p "$fx/partial/statements"; git --git-dir="$fx/origin.git" cat-file blob "$m:statements/f1.lean" > "$fx/partial/statements/f1.lean"
  git -C "$fx/partial" add statements/f1.lean
  msg=$(git --git-dir="$fx/origin.git" log -1 --format=%B "$m" | awk '!($1 == "Receipt:" && $2 == 52) && !($1 == "Submitted-by:" && /bob/)')
  msg=${msg/2 files/1 files}
  GIT_AUTHOR_NAME="github-actions[bot]" GIT_AUTHOR_EMAIL="41898282+github-actions[bot]@users.noreply.github.com" \
    GIT_COMMITTER_NAME="github-actions[bot]" GIT_COMMITTER_EMAIL="41898282+github-actions[bot]@users.noreply.github.com" \
    git -C "$fx/partial" commit -q -m "$msg"
  p=$(git -C "$fx/partial" rev-parse HEAD); git -C "$fx/partial" push -q -f origin HEAD:main; rm -rf "$fx/partial"
  rm -f "$MOCK_SITE/credits.log"; run_land
  m=$(main_now)
  (( RC == 0 )) && [[ $(reported 51) == "landed $p" && $(reported 52) == "landed $m" && $m != "$p" ]] ||
    fail "partial: rc $RC, 51 $(reported 51), 52 $(reported 52), main $m (51 at $p) $(grep -E 'batch|52' "$fx/err.land" | tail -3)"
}
# 15b. The work job with less than SITE_SPLIT_WORK_MIN left before the claim's deadline: nothing sent, an empty
# result.json (the upload still finds one), and the land job gives every file back keeping its place
case_worknotime() {
  setup
  printf '%s\n' "51 statements/f1.lean alice f1" "52 proofs/s2.lean bob p-s2" | claim
  run_claim; : > "$MOCK_LF/posts.log"
  SITE_SPLIT_WORK_MIN=999999 run_work
  (( RC == 0 )) && jq -e '.v == 2 and .batches == {}' "$fx/result.json" > /dev/null && [[ ! -s $MOCK_LF/posts.log ]] ||
    fail "worknotime: rc $RC $(cat "$fx/result.json" 2>/dev/null) $(tail -2 "$fx/err.work")"
  grep -q "work: the claim's deadline is too near" "$fx/err.work" || fail "worknotime: not said"
  run_land; nothing_landed worknotime; keeps worknotime 51 52
}
# 17. release (site_final, the claim job's give-back): from the claim job's outputs alone (no claim.json, no key): every
# receipt the claim holds back keeping its place, the stored needsLocal kept; again: nothing (it holds nothing); an
# unusable claim id or receipts: nothing sent
case_release() {
  local n
  setup
  claim <<< $'71 statements/h1.lean alice h1\n72 proofs/s2.lean bob p-s2'
  jq 'map(if .seq == 72 then . + {needsLocal: true} else . end)' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
  run_claim; rm -f "$fx/claim.json"
  rel() { RC=0; WS="$fx/ws-claim" BC="$fx/bc-rel" SITE_SPLIT=release SITE_SPLIT_CLAIM_ID="${1:-$CL}" SITE_SPLIT_RECEIPTS="${2:-$RCPTS}" SITE_SPLIT_NEEDLOC="$NLOC" \
    LEANFAST_URL="" LEANFAST_KEY_ID="" LEANFAST_SECRET="" sb > /dev/null 2> "$fx/err.rel" || RC=$?; }
  rel
  (( RC == 0 )) && [[ $(reported 71) == "defer the claim's landing did not finish: tried again" ]] &&
    jq -e 'select(.seq == 72 and .outcome == "defer" and .needsLocal == true)' "$MOCK_SITE/reports.log" > /dev/null &&
    ! jq -e 'select(.seq == 71 and (.needsLocal or .keep or .slow or .runnerFault))' "$MOCK_SITE/reports.log" > /dev/null || fail "release: rc $RC $(cat "$MOCK_SITE/reports.log" 2>/dev/null) $(tail -2 "$fx/err.rel")"
  n=$(grep -c . "$MOCK_SITE/reports.log"); rel
  (( RC == 0 && $(grep -c . "$MOCK_SITE/reports.log") == n )) && grep -q 'holds nothing any more' "$fx/err.rel" || fail "release again: rc $RC $(tail -2 "$fx/err.rel")"
  # (main's history unreadable: nothing given back, the claim left to lapse (a receipt it pushed is never deferred))
  setup; claim <<< $'73 statements/h3.lean alice h3'; run_claim; rm -f "$fx/claim.json"
  SITE_SPLIT_MAIN_URL="file://$fx/nowhere.git" rel
  (( RC != 0 )) && ! jq -e 'select(.seq == 73)' "$MOCK_SITE/reports.log" > /dev/null 2>&1 && grep -q "history could not be read" "$fx/err.rel" ||
    fail "release: unreadable history: rc $RC $(tail -2 "$fx/err.rel")"
  rm -f "$fx/nowhere.git"
  # (a receipt the claim job found landed earlier (output landed=): left held, never deferred)
  SITE_SPLIT_LANDED=73 rel
  (( RC == 0 )) && ! jq -e 'select(.seq == 73)' "$MOCK_SITE/reports.log" > /dev/null 2>&1 || fail "release: landed earlier deferred: $(cat "$MOCK_SITE/reports.log" 2>/dev/null)"
  n=$(grep -c . "$MOCK_SITE/requests.log")
  rel "c1; x"; (( RC != 0 )) || fail "release: an unusable claim id"
  rel "$CL" "71 x"; (( RC != 0 )) || fail "release: unusable receipts"
  (( $(grep -c . "$MOCK_SITE/requests.log") == n )) || fail "release: something sent for unusable outputs"
}
# (claim.json a link, even to the claim job's very file: never read; the claim given back from the outputs)
case_claimlink() {
  forged ""; mv "$fx/claim.json" "$fx/claim.real"; ln -s "$fx/claim.real" "$fx/claim.json"; run_land
  (( RC != 0 )) || fail "claimlink: rc $RC"
  nothing_landed claimlink; grep -q 'cannot be read, or is a link' "$fx/err.land" || fail "claimlink: not said"
  rm -f "$fx/claim.json" "$fx/claim.real"
}
# (r_presend before the handoff: a claim whose every file is owed a check alone is finished by the claim job, each
# back for a hosted runner: no work run)
case_presend() {
  setup
  claim <<< $'91 statements/k1.lean alice k1\n92 statements/k2.lean bob k2'
  jq 'map(.slow = 1)' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
  run_claim
  [[ $(sed -n 's/^work=//p' "$fx/out") == 0 && ! -e $fx/claim.json ]] || fail "presend: handed over: $(cat "$fx/out" 2>/dev/null)"
  for q in 91 92; do
    jq -e --argjson s "$q" 'select(.seq == $s and .outcome == "defer" and .needsLocal == true and (.reason | startswith("needs hosted runner: owed a check alone")))' \
      "$MOCK_SITE/reports.log" > /dev/null || fail "presend: $q $(reported "$q")"
  done
}
# (a receipt the site reports kept before ("refused": its backstop clock runs) is never left to the rented runner: back
# for a hosted runner at once; the claim's other file goes to the work run as usual)
case_refused() {
  setup
  claim <<< $'95 statements/k5.lean alice k5\n96 statements/k6.lean bob k6'
  jq 'map(if .seq == 95 then . + {refused: 2} else . end)' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
  run_claim
  [[ $(sed -n 's/^work=//p' "$fx/out") == 1 ]] || fail "refused: not handed over: $(cat "$fx/out" 2>/dev/null)"
  jq -e '.state[0].needLoc != "" and .state[1].needLoc == "" and .state[1].verdict == ""' "$fx/claim.json" > /dev/null || fail "refused: claim.json state $(jq -c .state "$fx/claim.json")"
  grep -q 'kept before (its backstop clock runs)' "$fx/err.claim" || fail "refused: not said"
  # (reported at once, before the work run: never held behind it)
  jq -e 'select(.seq == 95 and .outcome == "defer" and .needsLocal == true)' "$MOCK_SITE/reports.log" > /dev/null &&
    ! jq -e 'select(.seq == 96)' "$MOCK_SITE/reports.log" > /dev/null || fail "refused: reports $(cat "$MOCK_SITE/reports.log" 2>/dev/null)"
}
# (the early report of a file back for a hosted runner lost, twice: nothing goes to the rented runner, every file back
# with the claim job's own report, the marked one still marked)
case_heldback() {
  setup
  claim <<< $'95 statements/k5.lean alice k5\n96 statements/k6.lean bob k6'
  jq 'map(if .seq == 95 then . + {refused: 2} else . end)' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
  echo 6 > "$MOCK_SITE/report503"
  SITE_SPLIT_REPORT_PAUSE=0 run_claim
  [[ $(sed -n 's/^work=//p' "$fx/out") == 0 && ! -e $fx/claim.json ]] || fail "heldback: handed over: $(cat "$fx/out" 2>/dev/null)"
  jq -e 'select(.seq == 95 and .outcome == "defer" and .needsLocal == true)' "$MOCK_SITE/reports.log" > /dev/null &&
    [[ $(reported 96) == "defer not sent to the rented runner this time (the site's report failed): tried again" ]] ||
    fail "heldback: reports $(cat "$MOCK_SITE/reports.log" 2>/dev/null) $(tail -3 "$fx/err.claim")"
  # (the site acknowledges 95 only at the second try: handed over then, 95 reported once, 96 to the work run)
  setup
  claim <<< $'95 statements/k5.lean alice k5\n96 statements/k6.lean bob k6'
  jq 'map(if .seq == 95 then . + {refused: 2} else . end)' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
  echo 95 > "$MOCK_SITE/notrecorded"
  SITE_SPLIT_REPORT_PAUSE=0 run_claim
  [[ $(sed -n 's/^work=//p' "$fx/out") == 1 ]] && (( $(nrep 95) == 1 )) && (( $(nrep 96) == 0 )) &&
    jq -e '.state[0].reported == "1"' "$fx/claim.json" > /dev/null || fail "heldback (second try): $(cat "$fx/out" 2>/dev/null) $(cat "$MOCK_SITE/reports.log" 2>/dev/null)"
}
# (a file back for a hosted runner takes its submission's other file with it, reported before the handoff; another
# submission's file goes to the work run)
case_sibling() {
  setup
  claim <<< $'97/sx statements/k7.lean alice k7\n98/sx statements/k8.lean alice k8\n99 statements/k9.lean bob k9\n100/sx junk/k0.lean alice k0'
  jq 'map(if .seq == 97 then . + {refused: 1} else . end)' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
  echo 100 > "$MOCK_SITE/notrecorded"   # (a rejected sibling's report not taken at the first try: tried again before the handoff)
  SITE_SPLIT_REPORT_PAUSE=0 run_claim
  [[ $(sed -n 's/^work=//p' "$fx/out") == 1 ]] || fail "sibling: not handed over: $(cat "$fx/out" 2>/dev/null) $(tail -3 "$fx/err.claim")"
  jq -e 'select(.seq == 98 and .outcome == "defer" and .needsLocal == true and (.reason | contains("its submission'"'"'s statements/k7.lean")))' \
    "$MOCK_SITE/reports.log" > /dev/null && ! jq -e 'select(.seq == 99)' "$MOCK_SITE/reports.log" > /dev/null &&
    jq -e '.state[2].verdict == ""' "$fx/claim.json" > /dev/null && [[ $(reported 100) == "rejected "* ]] || fail "sibling: reports $(cat "$MOCK_SITE/reports.log" 2>/dev/null)"
}
# (the claim's answer lost: the give-back has the claim id alone, reads what the claim holds again (the same claim id),
# and gives it back, its stored needsLocal kept)
case_lostanswer() {
  setup
  claim <<< $'71 statements/h1.lean alice h1\n72 statements/h2.lean bob h2'
  jq 'map(if .seq == 72 then . + {needsLocal: true} else . end)' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
  run_claim; rm -f "$fx/claim.json"; : > "$MOCK_SITE/$LA_PRE"
  RC=0; WS="$fx/ws-claim" BC="$fx/bc-rel" SITE_SPLIT=release SITE_SPLIT_CLAIM_ID="$CL" SITE_SPLIT_RECEIPTS="" SITE_SPLIT_NEEDLOC="" \
    LEANFAST_URL="" LEANFAST_KEY_ID="" LEANFAST_SECRET="" sb > /dev/null 2> "$fx/err.rel" || RC=$?
  (( RC == 0 )) && jq -e 'select(.seq == 72 and .outcome == "defer" and .needsLocal == true)' "$MOCK_SITE/reports.log" > /dev/null &&
    jq -e 'select(.seq == 71 and .outcome == "defer" and (.needsLocal | not))' "$MOCK_SITE/reports.log" > /dev/null &&
    grep -q "$LA_SAID" "$fx/err.rel" || fail "lostanswer ($LA_SAID): rc $RC $(cat "$MOCK_SITE/reports.log" 2>/dev/null) $(tail -2 "$fx/err.rel")"
}
# (with the site's detail, even while the site claims nothing (paused): the receipts from the renewal; an older site:
# read again with the same claim id)
case_lostanswers() {
  LA_SAID='those the site says it holds' LA_PRE='paused' case_lostanswer
  LA_SAID='its answer was lost: read again' LA_PRE='nodetail' case_lostanswer
}
# vland <claim> <receipt> <path> <content> [<handle>] [<file with more message>]: a landing on origin's main by the job's identity, as the land job
# makes one ("[site] 1 files (claim <claim>)", its Receipt: line), holding <content> at <path>
vland() {
  local d="$fx/vl"
  rm -rf "$d"; git clone -q "file://$fx/origin.git" "$d" 2>/dev/null; mkdir -p "$d/$(dirname "$3")"; printf '%s' "$4" > "$d/$3"; git -C "$d" add -A
  GIT_AUTHOR_NAME="github-actions[bot]" GIT_AUTHOR_EMAIL="41898282+github-actions[bot]@users.noreply.github.com" \
    GIT_COMMITTER_NAME="github-actions[bot]" GIT_COMMITTER_EMAIL="41898282+github-actions[bot]@users.noreply.github.com" \
    git -C "$d" commit -q -F <(printf '[site] 1 files (claim %s)\n\nReceipt: %s %s %s\n' "$1" "$2" "$3" "${5:-alice}"; [[ -z ${6:-} ]] || cat "$6")
  git -C "$d" push -q origin HEAD:main 2>/dev/null; git -C "$d" rev-parse HEAD
}
# (the give-back's check of main: a landing is believed only with the receipt's bytes at its path, from a claim that held
# it; any path the site accepts (an apostrophe); a receipt a claim held more than ten days ago is left held, unknown)
case_verify() {
  local cl0 c73 c74 o71 k
  setup
  claim <<< $'71 statements/h1.lean alice h1\n72 statements/h2.lean bob h2\n73 statements/h3.lean carol h3\n74 statements/o\'k.lean dave h4\n75 statements/h5.lean erin h5'
  CL=$(cid 600 7); cl0=$(jq -r '.[0].claims[0]' "$MOCK_SITE/claim.json")
  o71=$(cid 7200 55)   # (a claim that held 71 alone: its landing of 72 is not 72's)
  jq -c --arg o "$o71" 'map(if .seq == 75 then .claims = ["c2020010100000011"] elif .seq == 71 then .claims += [$o] else . end)' "$MOCK_SITE/claim.json" > "$MOCK_SITE/claimfiles.json"
  jq -c 'map(.seq)' "$MOCK_SITE/claim.json" > "$MOCK_SITE/held.json"; printf '%s' "$CL" > "$MOCK_SITE/claimid"
  vland "$cl0" 71 statements/h1.lean other-bytes > /dev/null
  vland "$o71" 72 statements/h2.lean h2 bob > /dev/null
  # (73's landing message over a pipe's buffer, as a 200-file landing's is: its parents still counted)
  { echo; for (( k = 0; k < 3000; k++ )); do printf 'Submitted-by: someone-with-a-long-handle-%05d via an agent and a model name\n' "$k"; done; } > "$fx/bigmsg"
  c73=$(vland "$(jq -r '.[2].claims[0]' "$MOCK_SITE/claim.json")" 73 statements/h3.lean h3 carol "$fx/bigmsg"); c74=$(vland "$CL" 74 "statements/o'k.lean" h4 dave)
  RC=0; WS="$fx/ws-claim" BC="$fx/bc-rel" SITE_SPLIT=release SITE_SPLIT_CLAIM_ID="$CL" SITE_SPLIT_RECEIPTS="71 72 73 74 75" SITE_SPLIT_NEEDLOC="" \
    LEANFAST_URL="" LEANFAST_KEY_ID="" LEANFAST_SECRET="" sb > /dev/null 2> "$fx/err.rel" || RC=$?
  (( RC == 0 )) && [[ $(reported 71) == defer* && $(reported 72) == defer* && $(reported 73) == "landed $c73" && $(reported 74) == "landed $c74" ]] &&
    (( $(nrep 75) == 0 )) && grep -q 'receipt 75: whether it landed cannot be told' "$fx/err.rel" ||
    fail "verify: rc $RC $(cat "$MOCK_SITE/reports.log" 2>/dev/null) $(tail -3 "$fx/err.rel")"
}
# (a receipt landed earlier in the submission of a kept one: reported landed before the handoff, so the site releases
# the submission whole; the other submission's file goes to the work run)
case_earlylanded() {
  local c81
  setup
  claim <<< $'81/sy statements/e1.lean alice e1\n82/sy statements/e2.lean alice e2\n83 statements/e3.lean bob e3'
  jq 'map(if .seq == 82 then . + {refused: 1} else . end)' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
  c81=$(vland "$(jq -r '.[0].claims[0]' "$MOCK_SITE/claim.json")" 81 statements/e1.lean e1 alice)
  run_claim
  [[ $(sed -n 's/^work=//p' "$fx/out") == 1 && $(reported 81) == "landed $c81" ]] && (( $(nrep 83) == 0 )) &&
    jq -e 'select(.seq == 82 and .outcome == "defer" and .needsLocal == true)' "$MOCK_SITE/reports.log" > /dev/null &&
    jq -e '.state[0].reported == "1"' "$fx/claim.json" > /dev/null || fail "earlylanded: $(cat "$fx/out" 2>/dev/null) $(cat "$MOCK_SITE/reports.log" 2>/dev/null) $(tail -3 "$fx/err.claim")"
}
CASES=(case_basic case_gone_credit case_bytes case_cap45 case_dup case_alien case_shorttry case_week case_boxn case_runs case_art
  case_noremote case_worknotime case_rerun case_partial case_release case_claimlink case_presend case_refused case_heldback
  case_sibling case_lostanswers case_rerun_detail case_verify case_earlylanded)
for c in "${CASES[@]}"; do "$c"; done

# 18. Mutation checks: each guard below, broken in a copy of the tools (TOOLS), makes its case fail.
# mutant <name> <case> <file> <from> <to> [<from> <to>]...: every <from> in <file> exactly once, else the check itself fails
mutant() {
  local name=$1 cs=$2 f=$3 before; shift 3
  rm -rf "$fx/mut"; mkdir -p "$fx/mut"; cp "$here/tools/"{site_batch.sh,site_batch_remote.sh,site_split.sh,batch_lib.sh,leanfast.py} "$fx/mut/"
  python3 -I - "$fx/mut/$f" "$@" <<'PY' || { fail "18: mutant '$name': its guard is not in $f"; return; }
import sys
p, pairs = sys.argv[1], sys.argv[2:]
s = open(p).read()
for a, b in zip(pairs[::2], pairs[1::2]):
    if s.count(a) != 1: sys.exit(1)
    s = s.replace(a, b)
open(p, "w").write(s)
PY
  before=$FAILS; TOOLS=$fx/mut
  "$cs" 2> /dev/null
  TOOLS=$here/tools
  if (( FAILS > before )); then FAILS=$before; else fail "18: mutant '$name' survives $cs"; fi
}
mutant "week rule: r_infra blocks in land" case_week site_batch_remote.sh \
  '    if [[ ${SPLIT:-} == land ]]; then split_box_back "$k" "$why"' '    if false; then :'
mutant "week rule: r_runner counts a runnerFault in land" case_week site_batch_remote.sh \
  '  if [[ ${SPLIT:-} == land ]] && { [[ ${R_RUNNER_V:-} != fault ]]' '  if false && { [[ ${R_RUNNER_V:-} != fault ]]'
mutant "week rule: plan() blocks in land" case_week site_batch.sh \
  '  if [[ $SPLIT == land ]]; then VERDICT[$1]=""; REASON[$1]=""; split_box_back "$1" "$2"; else block "$@"; fi' '  block "$@"'
mutant "40 jobs a batch at most" case_cap45 site_split.sh 'elif ($j | length) > $max then' 'elif false then'
mutant "each receipt once in a batch, and exactly one job taken (not the first of several)" case_dup site_split.sh \
  'elif ([$j[] | .id] | unique | length) != ($j | length) then' 'elif false then' \
  'if length == 1 then .[0] else empty end' 'if length >= 1 then .[0] else empty end'
mutant "the claim's bytes (content_sha256)" case_bytes site_split.sh \
  '| ($t == null and $r == null) or ($t != null and $t != $w[.id].sha) or ($r != null and $r != $w[.id].sha)) then' '| false) then'
mutant "a try timeout no shorter than the lane's" case_shorttry site_split.sh \
  'elif $b.try_timeout_s < $try then' 'elif false then'
mutant "a batch view must name its try timeout" case_shorttry site_split.sh \
  'elif ($b.try_timeout_s | type) != "number" or $b.try_timeout_s != ($b.try_timeout_s | floor) then' 'elif false then'
mutant "a kept receipt to a hosted runner" case_refused site_split.sh 'if [[ ${REFUSED[$i]:-0} =~ ^[1-9][0-9]*$ ]]; then' 'if false; then'
mutant "progress only for a check's own outcome" case_week site_split.sh '|| ${VERDICT[$i]:-} == rejected ]]; then split_out' '|| -n ${VERDICT[$i]:-} ]]; then split_out'
mutant "release: unreadable history gives nothing back" case_release site_split.sh '      return 1
    fi
    landed=""' '      ver=""
    fi
    landed=""'
mutant "release: landed earlier never deferred" case_release site_split.sh '<<< "${SITE_SPLIT_LANDED:-}"' '<<< ""'
mutant "partial rerun: landed receipts stay batch-mates" case_partial site_split.sh '    [[ -n ${SPLIT_HERE[$i]:-} ]] || continue' '    continue'
mutant "the work job's own minimum" case_worknotime site_batch.sh 'time_left "$(( 10#$work_min ))" ||' 'true ||'
mutant "decided files reported before the handoff" case_refused site_split.sh '    if split_report_decided; then split_handoff;' '    if true; then split_handoff;'
mutant "no handoff while a file back for a hosted runner is held" case_heldback site_split.sh '  ! split_held_back
}' '  true
}'
mutant "a sibling goes to a hosted runner too" case_sibling site_split.sh '  split_siblings; defer_dependents' '  defer_dependents'
mutant "only acknowledged rows count as reported" case_heldback site_split.sh '| .results[]? | select(.ok == true) | .seq' '| .results[]? | .seq'
mutant "a submission is released whole before the handoff" case_sibling site_split.sh \
  '[[ -n ${SUBM[$i]:-} && $subs == *" ${SUBM[$i]} "* && -z ${REPORTED[$i]:-} ]] && return 0' ':'
mutant "a lost claim answer read again" case_lostanswers site_split.sh '  if [[ -z $rs && -n $hasdet ]]; then' '  if false; then' \
  '  elif [[ -z $rs ]]; then' '  elif false; then'
mutant "site_final reports a checked landing landed" case_rerun_detail site_split.sh '    if ! ver=$(split_verified_landings "$c" "$det"); then' '    if ! ver=$(true); then'
mutant "a landing believed only with the receipt's bytes at its path" case_verify site_split.sh \
  '      [[ $(git -C "$BC/rel.git" rev-parse -q --verify "$h:$p" 2> /dev/null) == "${DB[$s]}" ]] && printf' '      true && printf'
mutant "a landing believed only from a claim that held the receipt" case_verify site_split.sh \
  '[[ -n ${DP[$s]:-} && ${DP[$s]} == "$p" && ${DC[$s]} == *" $cl "* ]] || continue' '[[ -n ${DP[$s]:-} && ${DP[$s]} == "$p" ]] || continue'
mutant "parents counted from the whole commit object" case_verify site_split.sh \
  "awk 'NF == 0 { b = 1 } !b && \$1 == \"parent\" { n++ } END { print n + 0 }') || x=\"\"" "sed '/^\$/q' | grep -c '^parent ') || x=0"
mutant "a claim older than the history read: unknown, left held" case_verify site_split.sh '|| (( t < cutoff )); then printf' '|| false; then printf'
mutant "a landed sibling reported before the handoff" case_earlylanded site_split.sh '  local r ans s k try
  split_early_landed' '  local r ans s k try'
mutant "the work run on rented-lane only" case_runs site_split.sh 'select(.head_branch == $r and' 'select(true and'
mutant "after 3 earlier claims, a hosted runner" case_boxn site_split.sh 'if (( SPLIT_BOX_MAX > 0 && n >= SPLIT_BOX_MAX )); then' 'if false; then'
mutant "land's own budget, not SITE_CHECK_MAX" case_basic site_batch.sh \
  'if [[ $SPLIT == land ]]; then time_left "$land_min" ||' 'if [[ $SPLIT == land ]]; then time_left "$check_max" ||'
mutant "a receipt the claim no longer holds is not credited" case_gone_credit site_batch.sh \
  '  [[ -z ${SPLIT_GONE[$i]:-} ]] || continue' '  true || continue'
mutant "no progress for an unusable result" case_art site_split.sh 'split_progress() {
  local i' 'split_progress() {
  local i; split_out progress=1; return 0'
mutant "site_final leaves this claim's landings held" case_rerun site_split.sh '    if grep -qxF -- "$s" <<< "$landed"; then' '    if false; then'
mutant "a rerun finds its own landing" case_rerun site_split.sh '    split_landed_here "$i" || true' '    false || true'
mutant "no exit 9 in land" case_noremote site_batch.sh \
  'if [[ $SPLIT == land ]] && (( ! REMOTE )); then SPLIT_NOREMOTE=1;' 'if false; then SPLIT_NOREMOTE=1;'
mutant "claim.json never a link" case_claimlink site_split.sh '[[ -n $f && -f $f && ! -L $f && -r $f ]]' '[[ -n $f && -f $f && -r $f ]]'
mutant "r_presend before the handoff" case_presend site_split.sh '  if (( REMOTE )); then r_params; r_presend || true; r_hosted; fi' '  :'
rm -rf "$fx/mut"

(( FAILS == 0 )) || { echo "$FAILS failures" >&2; exit 1; }
echo "site lane split: all checks passed"
