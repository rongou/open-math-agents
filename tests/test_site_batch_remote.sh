#!/usr/bin/env bash
# tools/site_batch.sh's remote path (tools/site_batch_remote.sh, SITE_REMOTE_WAVES=1) against a local origin, the mock
# site (tests/mock_site.py) and a mock checking server (tests/mock_leanfast.py, signed requests): the claim sized to the
# server's room; the whole claim sent at once (order key, client_batch_id, try_timeout_s, lease_s, oma_commit); a full
# queue (429) and room 0; a timeout under the second-try rule; faults; wave landing while a straggler runs; a statement
# and its proof in one submission; the default mode (the server's acceptance checked here); an older env_commit. Then
# one case per review finding (10-21): parts that fit the room, liveness and leases, cancelling, signatures, bounded
# infra deferrals and exit 7, the env_commit blob rule, unrecorded wave rows, lost batches, parity for land, timeout
# phases, catalogue and local prerequisites, chains. Round 2 (22-36): one case per finding A-O. Round 3 (37-45): one
# case per behavioural fix (findings 1-5, 7, 8). Round 4 (46-52): findings 1-7. Round 5 (53-61): one case per
# behavioural fix (two majors, the nits). Round 6 (62-63). After round 7 (64-66): the follow-up minors and nit. Rebased
# on site-second-try 68e6418 (67-68): runner failures on the server (runnerFault, at most SITE_RUNNER_FAULTS) and
# slowPassed. Rebased on 63bac52 (69): SITE_RUNNER_FAULTS decimal, slowPassed with SITE_SECOND_TRY=0. Rebased on main
# (70): timing logs. Round 10 (17, extended: every terminal state read from the batch; 27; 71-76): a file at the
# runner-fault cap checked here, never sent, with the time kept for it; only a check that reached Lean is a runner
# failure (lease expired, sync busy, exit 75, the checker not started, a lock wait: r_infra; the audit marker: a
# runner failure); a parity fault checked here; slowPassed only for a pass of what was meant; SITE_SECOND_TRY=0 turns
# the remote path off; no verdict here at the cap, runnerFaults null or "0". Round 11 (3, 19, 31, 38, 68, 70, 74
# changed; 71b, 77-80): the time kept for the checks here (no wave past it, cancels within 30 s); SITE_NO_LOCAL_LEAN=1
# (nothing checked here: back for a hosted runner, needsLocal, noLocal; refused without land mode); a check alone owed
# is made here, never sent; a cap of 0; classification by lts-check's own words and fields (a forged "leanfast:" line,
# the shortest rule's lazy read, the audit's output); timing lines from numbers only. OMA_NO_LOCAL_CHECKS (81): the
# runner's own switch implies SITE_NO_LOCAL_LEAN and forces land and defer; every route that would check here goes back.
# Round 12 (2, 77 changed; 71c, 82-84): every step of a wave cut at the time kept for the checks here (a slow push); the
# server down or full: a runner with Lean claims only the needsLocal files (needsLocalOnly) and checks them; needsLocal
# kept on deferrals of files that still need a check with Lean on a runner; a short retry once the site routes them;
# leading zeros in numbers from the environment; exit 7 for a claim without counts under SITE_NO_LOCAL_LEAN. Round 13
# (85-87): a slow read of the review flags never runs a wave past the time kept; the files that must be checked here
# (and their prerequisites) first; the stored needsLocal kept on a deferral of a file not checked. Round 13,
# Antigravity (88): a renewal cut at the time kept is not a lapse; a real lapse still is.
# Without SITE_REMOTE_WAVES nothing changes: tests/test_site_batch.sh. Run: bash tests/test_site_batch_remote.sh
# (CI: TEST_PARALLEL=6, six shards at once, below; one case alone: TEST_CASES=41; unknown ids refused)
set -uo pipefail
# (each case changes the stubbed search: the list shared between jobs, tools/batch_lib.sh shared_open_batches, is
# tested in tests/test_open_share.sh)
export BATCH_LIST_SHARE=0
# Parallel shards (CI): TEST_SHARD=i/n runs only the cases dealt to shard i of n. The cases are dealt by their measured
# seconds (CASE_SECONDS, each case alone on a 4-vCPU box; longest first, each to the least loaded shard; a case not listed counts 20 s), so every case
# (a new one too) is in exactly one shard and the shards take about the same time. TEST_CASES="3 7b 41": only those.
# Neither set: every case, in order. Each shard has its own mock servers, ports and files (fx), so shards can run at once.
CASE_SECONDS="1:3 2:15 3:4 4:5 5:22 6:6 7:3 8:2 7b:8 9:2 10:7 11:44 12:12 13:1 14:45 15:4 16:12 17:8 18:2 19:2 20:4 21:9 22:3 23:15
24:10 25:2 26:77 27:7 28:10 29:10 30:2 31:2 32:4 33:3 34:2 35:2 36:11 37:43 38:3 39:11 40:12 41:111 42:3 43:4 44:2
45:51 46:7 47:43 48:2 49:5 50:76 51:9 52:10 53:17 54:9 55:21 56:66 57:2 58:16 59:13 60:8 61:3 62:17 63:15 64:13 65:21
66:1 67:9 68:12 69:3 71:61 72:6 73:5 74:4 75:2 76:5 77:8 78:3 79:1 80:3 71b:172 71c:71 70:5 81:11 82:6 83:31 84:3
85:64 86:83 87:3 88:73 89:30 90:80 91:55"
# The case ids, from this file's own guards (a guard that is not `if want <id>; then` at a line's start is no case)
ALLCASES=" $(awk '/^if want [^;[:space:]]+; then/ { c = $3; sub(/;$/, "", c); printf "%s ", c }' "$0") "
[[ $ALLCASES =~ [^[:space:]] ]] || { echo "no cases found in $0" >&2; exit 2; }
MINE=""
if [[ -n ${TEST_CASES+x} ]]; then
  [[ -z ${TEST_SHARD:-}${TEST_PARALLEL:-} ]] || { echo "TEST_CASES with TEST_SHARD or TEST_PARALLEL: give one of them" >&2; exit 2; }
  read -r -a sel <<< "${TEST_CASES//[$'\n\r']/ }"   # (newlines too: every line of it, not the first only)
  (( ${#sel[@]} )) || { echo "TEST_CASES is empty: want case ids, e.g. TEST_CASES=\"3 7b 41\"" >&2; exit 2; }
  MINE=" "
  for c in "${sel[@]}"; do
    [[ $ALLCASES == *" $c "* ]] || { echo "TEST_CASES: no case $c (cases:$ALLCASES)" >&2; exit 2; }
    [[ $MINE == *" $c "* ]] || MINE+="$c "   # (a case named twice: once)
  done
elif [[ -n ${TEST_SHARD:-} ]]; then
  [[ -z ${TEST_PARALLEL:-} ]] || { echo "TEST_SHARD with TEST_PARALLEL: give one of them" >&2; exit 2; }
  [[ $TEST_SHARD =~ ^([1-9])/([1-9])$ ]] && (( BASH_REMATCH[1] <= BASH_REMATCH[2] )) || { echo "TEST_SHARD=$TEST_SHARD: want i/n, 1 <= i <= n <= 9" >&2; exit 2; }
  SHARD_I=${BASH_REMATCH[1]}
  # (the weights through the environment, not awk -v: a -v value with a newline is an error in BSD awk)
  MINE=$(W="$CASE_SECONDS" awk -v i="$SHARD_I" -v n="${BASH_REMATCH[2]}" '
    BEGIN { m = split(ENVIRON["W"], a, /[[:space:]]+/); for (k = 1; k <= m; k++) if (split(a[k], p, ":") == 2) s[p[1]] = p[2] + 0
            for (j = 1; j <= n; j++) load[j] = 0 }
    /^if want [^;[:space:]]+; then/ { c = $3; sub(/;$/, "", c); id[++N] = c; t[N] = (c in s) ? s[c] : 20 }
    END { if (N == 0) exit 1
      # longest first (ties: file order), each to the least loaded shard (ties: the lowest)
      for (k = 1; k <= N; k++) o[k] = k
      for (k = 2; k <= N; k++) for (j = k; j > 1 && t[o[j]] > t[o[j-1]]; j--) { x = o[j]; o[j] = o[j-1]; o[j-1] = x }
      for (k = 1; k <= N; k++) { b = 1; for (j = 2; j <= n; j++) if (load[j] < load[b]) b = j; load[b] += t[o[k]]; if (b == i) printf "%s ", id[o[k]] }
    }' "$0") || { echo "TEST_SHARD=$TEST_SHARD: the cases could not be dealt to the shards" >&2; exit 2; }
  [[ $MINE =~ [^[:space:]] ]] || { echo "TEST_SHARD=$TEST_SHARD: no case in this shard (fewer cases than shards?)" >&2; exit 2; }
  MINE=" $MINE "
  echo "shard $TEST_SHARD: cases$MINE" >&2
fi
# Each case's seconds go to stderr ("case 41: 114 s"): the numbers for CASE_SECONDS when the cases change
want() { [[ -z $MINE || $MINE == *" $1 "* ]] || return 1; case_done; CASE=$1; CASE_T0=$SECONDS; CASES_RUN=$(( ${CASES_RUN:-0} + 1 )); }
case_done() { [[ -z ${CASE:-} ]] || echo "case $CASE: $(( SECONDS - CASE_T0 )) s" >&2; CASE=""; }
# TEST_PARALLEL=n (CI: one job, one runner): the n shards at once, each a run of this file with TEST_SHARD=i/n; their
# output in shard order once all are done; fails if any shard fails. Stopped (a cancel, Ctrl-C): every process of every
# shard (its mock servers, the run in flight) is stopped, the shards waited for, and the logs removed
if [[ -n ${TEST_PARALLEL:-} && -z ${TEST_SHARD:-} ]]; then
  [[ $TEST_PARALLEL =~ ^[1-9]$ ]] || { echo "TEST_PARALLEL=$TEST_PARALLEL: want 1..9" >&2; exit 2; }
  logs=$(mktemp -d); pids=(); rc=0
  # (set -m: each shard in a process group of its own.) A stop: one TERM to each process group under the shards (the
  # shard's own, and those timeout(1) makes: case 71c's push and its hook), then to every process still running from a
  # shard's files (its $fx, which every tool it runs is started from: tools/site_batch.sh's renewal loops leave the run's
  # tree on purpose, and their requests run under timeout(1)); up to 5 s, then KILL to all of them. A second INT or TERM
  # during it changes nothing (the trap ignores them), so the shards' own EXIT traps (mocks stopped, $fx removed) and
  # the removal of the logs always run.
  own=$(ps -o pgid= -p $$ | tr -d ' ')
  tree() { local c; for c in $(pgrep -P "$1" 2>/dev/null); do echo "$c"; tree "$c"; done; }
  strays() { local f; for f in "$logs"/*.fx; do [[ -s $f ]] && pgrep -f -- "$(cat "$f")/"; done 2>/dev/null; }
  stop_shards() {
    local p g k groups=" " left
    for p in "${pids[@]}" $(for p in "${pids[@]}"; do tree "$p"; done); do
      g=$(ps -o pgid= -p "$p" 2>/dev/null | tr -d ' ')
      [[ -n $g && -n $own && $g != "$own" && $groups != *" $g "* ]] && groups+="$g "
    done
    for g in $groups; do kill -TERM -- "-$g" 2>/dev/null; done
    for (( k = 0; k < 50; k++ )); do
      left=0; for g in $groups; do kill -0 -- "-$g" 2>/dev/null && left=1; done
      (( k == 10 )) && for p in $(strays); do kill -TERM "$p" 2>/dev/null; done   # (after the shards' own traps ran)
      (( left )) || [[ -n $(strays) ]] || break
      sleep 0.1
    done
    for g in $groups; do kill -KILL -- "-$g" 2>/dev/null; done
    for p in $(strays); do kill -KILL "$p" 2>/dev/null; done
    wait "${pids[@]}" 2>/dev/null
  }
  trap 'trap "" INT TERM; (( ${#pids[@]} )) && stop_shards; rm -rf -- "$logs"' EXIT
  trap 'exit 130' INT; trap 'exit 143' TERM
  set -m
  for (( i = 1; i <= TEST_PARALLEL; i++ )); do TEST_SHARD="$i/$TEST_PARALLEL" TEST_PARALLEL="" TEST_FX_FILE="$logs/$i.fx" "$BASH" "$0" > "$logs/$i" 2>&1 & pids+=($!); done
  for (( i = 1; i <= TEST_PARALLEL; i++ )); do
    st=0; wait "${pids[i - 1]}" || st=$?; unset "pids[i - 1]"   # (waited for: never signalled again)
    [[ -z ${GITHUB_ACTIONS:-} ]] || echo "::group::shard $i/$TEST_PARALLEL (exit $st)"
    cat "$logs/$i"
    [[ -z ${GITHUB_ACTIONS:-} ]] || echo "::endgroup::"
    if (( st != 0 )); then
      rc=1; msg="shard $i/$TEST_PARALLEL failed (exit $st): $(grep -m3 '^FAIL' "$logs/$i" | tr '\n' ' ')"
      if [[ -n ${GITHUB_ACTIONS:-} ]]; then echo "::error title=site batch remote::$msg"; else echo "$msg"; fi
    fi
  done
  if (( rc == 0 )); then echo "site batch remote: all $TEST_PARALLEL shards passed"; else echo "site batch remote: a shard FAILED"; fi
  exit "$rc"
fi
here=$(cd "$(dirname "$0")/.." && pwd)
fx=$(mktemp -d)
[[ -z ${TEST_FX_FILE:-} ]] || echo "$fx" > "$TEST_FX_FILE"   # (TEST_PARALLEL: the parent stops what runs from it)
export MOCK_SITE="$fx/site" MOCK_LF="$fx/lf" MOCK_LF_SECRET=00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff
mkdir -p "$MOCK_SITE" "$MOCK_LF"
# (ports: each mock binds a free port the system picks (port 0) and writes it to a file once bound, so runs at once,
# shards or not, never collide, and nothing answers in a mock's place)
MOCK_PORT_FILE="$fx/site.port" python3 -I "$here/tests/mock_site.py" 0 & MOCK=$!
MOCK_PORT_FILE="$fx/lf.port" python3 -I "$here/tests/mock_leanfast.py" 0 & MOCKLF=$!
trap 'kill $MOCK $MOCKLF 2>/dev/null; rm -rf "$fx"' EXIT
for _ in $(seq 1 100); do [[ -s $fx/site.port && -s $fx/lf.port ]] && break; kill -0 "$MOCK" 2>/dev/null && kill -0 "$MOCKLF" 2>/dev/null || break; sleep 0.05; done
PORT=$(cat "$fx/site.port" 2>/dev/null); LPORT=$(cat "$fx/lf.port" 2>/dev/null)
[[ $PORT =~ ^[0-9]+$ && $LPORT =~ ^[0-9]+$ ]] || { echo "FAIL: the mock servers did not start" >&2; exit 1; }
FAILS=0
fail() { echo "FAIL: $*" >&2; FAILS=$((FAILS + 1)); }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export REPO=o/r OMA_SITE="http://127.0.0.1:$PORT" SITE_OIDC=test-oidc NO_PROXY=127.0.0.1,localhost no_proxy=127.0.0.1,localhost
export BATCH_LIST_GAP=0 BATCH_LIST_RETRY_SLEEP=0 SITE_LIST_RETRY_SECONDS=0
export LEANFAST_URL="http://127.0.0.1:$LPORT" LEANFAST_KEY_ID=test-key LEANFAST_SECRET=$MOCK_LF_SECRET SITE_REMOTE_WAVES=1
up=0
for _ in $(seq 1 50); do
  kill -0 "$MOCK" 2>/dev/null && kill -0 "$MOCKLF" 2>/dev/null || break   # (a mock that could not bind its port: gone)
  curl -s -o /dev/null "$OMA_SITE/api/queue" && curl -s -o /dev/null "$LEANFAST_URL/v1/health" && { up=1; break; }; sleep 0.2
done
(( up )) || { echo "FAIL: the mock servers did not start (ports $PORT, $LPORT)" >&2; exit 1; }

mkdir -p "$fx/bin"
# a sleep that logs each pause ("<epoch> <seconds>" in $fx/sleeps) before it sleeps: PATH="$fx/sb:$PATH" (cases 60, 65)
mkdir -p "$fx/sb"; printf '#!/usr/bin/env bash\necho "$(date +%%s.%%N) $*" >> "%s"\nexec %s "$@"\n' "$fx/sleeps" "$(command -v sleep)" > "$fx/sb/sleep"; chmod +x "$fx/sb/sleep"
printf '%s\n' '#!/usr/bin/env bash' 'echo "unexpected gh $*" >&2; exit 1' > "$fx/bin/gh"; chmod +x "$fx/bin/gh"
# a search with no open batch (tools/batch_lib.sh list_open_batches reads it through gh: none here)
cat > "$fx/bin/gh" <<EOF
#!/usr/bin/env bash
[[ -e "$fx/ghfail" ]] && exit 1   # (87: the open batches cannot be listed)
if [[ " \$* " == *" search/issues "* ]]; then jq -r "\${!#}" <<< '{"total_count": 0, "incomplete_results": false, "items": []}'; exit \$?; fi
echo "unexpected gh \$*" >&2; exit 1
EOF
export PATH="$fx/bin:$PATH"
# the checker here (tools/batch_check.sh's place): every call logged; rejected if it says sorry or a proof has no statement
cat > "$fx/check.sh" <<EOF
#!/usr/bin/env bash
c=\$4; f=\$(git -C "\$WS" diff --name-only "\$c^" "\$c"); echo "\$f" >> "$fx/calls"
if git -C "\$WS" show "\$c:\$f" | grep -q clearflags; then rm -f "$fx/slowflags"; fi   # (85: the slow review read ends)
if git -C "\$WS" show "\$c:\$f" | grep -q slowlocal; then sleep 80; fi   # (86: a long check here)
if git -C "\$WS" show "\$c:\$f" | grep -q localnov; then exit 0; fi   # (no verdict at all: a runner failure here)
if git -C "\$WS" show "\$c:\$f" | grep -q sorry; then echo '{"verdict":"rejected","reason":"uses sorry"}'; exit 0; fi
id=\$(basename "\$f" .lean); pre=""
case "\$f" in proofs/*.R[0-9]*.H[0-9]*) pre=reductions/\${id%.H*}.lean ;; proofs/*) pre=statements/\$id.lean ;; esac
if [[ -n \$pre ]] && ! git -C "\$WS" cat-file -e "\$c:\$pre" 2>/dev/null; then echo '{"verdict":"rejected","reason":"no statement"}'; exit 0; fi
echo '{"verdict":"accepted","reason":"official"}'
EOF
chmod +x "$fx/check.sh"; export CHECK="$fx/check.sh"

# setup: a new case. The mock checking server is told first (POST /mock/reset): a request of an earlier case still
# sleeping in it (a postlate POST whose client gave up, say) then takes none of this case's state files when it wakes
setup() {
  curl -sf -o /dev/null -X POST "$LEANFAST_URL/mock/reset" || fail "the mock checking server did not start a new case"
  rm -rf "$fx/origin.git" "$fx/seed" "$fx/ws" "$fx/bc"* "${MOCK_SITE:?}"/* "${MOCK_LF:?}"/* "$fx/groups" "$fx/calls" "$fx/slowflags" "$fx/ghfail"
  git init -q --bare -b main "$fx/origin.git"; git init -q -b main "$fx/seed"
  mkdir -p "$fx/seed/statements" "$fx/seed/proofs" "$fx/seed/data"; echo '{}' > "$fx/seed/data/catalog.json"
  echo "s2" > "$fx/seed/statements/s2.lean"; echo "s3" > "$fx/seed/statements/s3.lean"; echo "s4" > "$fx/seed/statements/s4.lean"
  git -C "$fx/seed" add -A && GIT_COMMITTER_DATE="2026-11-01T00:00:00Z" git -C "$fx/seed" commit -qm main
  git -C "$fx/seed" push -q "file://$fx/origin.git" main
  git clone -q --filter=blob:none --no-checkout "file://$fx/origin.git" "$fx/ws" 2>/dev/null
  git -C "$fx/ws" checkout -q main
  mkdir -p "$fx/repo/tools"
  cp "$here/tools/site_batch.sh" "$here/tools/site_batch_remote.sh" "$here/tools/batch_lib.sh" "$here/tools/leanfast.py" "$fx/repo/tools/"
  echo true > "$MOCK_SITE/live"
  main0=$(git --git-dir="$fx/origin.git" rev-parse main)
}
ago() { date -u -d "@$(( $(date +%s) - $1 ))" +%Y-%m-%dT%H:%M:%S.%3NZ; }
claim() {   # "<seq>[/<submission>] <path> <handle> <content>" lines -> claim.json (receipt k received 3600-k s ago),
  local seq p h c out="" b s sub k=0 lines=()   # every file with slow 0, attempts 1, runnerFaults 0 (the second-try site)
  mapfile -t lines
  for l in "${lines[@]}"; do read -r seq _ <<< "$l"; sub=s${seq%%/*}; [[ $seq == */* ]] && sub=${seq#*/}; echo "$sub ${seq%%/*}" >> "$fx/groups"; done
  for l in "${lines[@]}"; do
    read -r seq p h c <<< "$l"; k=$(( k + 1 ))
    sub=s${seq%%/*}; [[ $seq == */* ]] && sub=${seq#*/}; seq=${seq%%/*}
    b=$(printf '%s' "$c" | git hash-object --stdin); s=$(printf '%s' "$c" | sha256sum | cut -d' ' -f1)
    out+=$(jq -nc --argjson q "$seq" --arg p "$p" --arg h "$h" --arg c "$c" --arg b "$b" --arg s "$s" --arg at "$(ago $(( 3600 - k )))" \
      --arg sub "$sub" --argjson g "$(awk -v s="$sub" '$1 == s { print $2 }' "$fx/groups" | sort -nu | jq -sc '.')" \
      '{seq: $q, path: $p, gitBlob: $b, sha256: $s, content: $c, handle: $h, receivedAt: $at, submission: $sub, group: $g, agent: "a", model: "m", claims: [], slow: 0, attempts: 1, runnerFaults: 0}')
    out+=$'\n'
  done
  jq -sc '.' <<< "$out" > "$MOCK_SITE/claim.json"
}
# until_polled <seconds>: back as soon as the run long-polls its batch's events (it is in its wait), else a FAIL after
# <seconds>
until_polled() {
  local end=$(( SECONDS + $1 ))
  until grep -q '"path": "/v1/batches/[^"]*/events' "$MOCK_LF/calls.log" 2>/dev/null; do (( SECONDS < end )) || { fail "the run never polled its batch"; return 1; }; sleep 0.05; done
}
slow() { jq --argjson s "$1" --argjson n "$2" 'map(if .seq == $s then . + {slow: $n} else . end)' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"; }
runf() { jq --argjson s "$1" --argjson n "$2" 'map(if .seq == $s then . + {runnerFaults: $n} else . end)' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"; }
# flags <seq>: the deferral's flags as reported ("slow runnerFault slowPassed keep", those present, in that order)
flags() { jq -r --argjson s "$1" 'select(.seq == $s) | [(if .slow then "slow" else empty end), (if .runnerFault then "runnerFault" else empty end), (if .slowPassed then "slowPassed" else empty end), (if .keep then "keep" else empty end)] | join(" ")' "$MOCK_SITE/reports.log" 2>/dev/null | tail -1; }
# shellcheck disable=SC2120  # (no arguments here: one claim each)
run() { RC=0; WS="$fx/ws" BC="$fx/bc" LANES=2 bash "$fx/repo/tools/site_batch.sh" "$@" > "$fx/out" 2> "$fx/err" || RC=$?; return $(( RC == 6 ? 0 : RC )); }
reported() { jq -r --argjson s "$1" 'select(.seq == $s) | .outcome + " " + (.sha // .reason // "")' "$MOCK_SITE/reports.log" 2>/dev/null | tail -1; }
local_checks() { if [[ -s $fx/calls ]]; then grep -c . "$fx/calls"; else echo 0; fi; }
posts() { if [[ -s $MOCK_LF/posts.log ]]; then grep -c . "$MOCK_LF/posts.log"; else echo 0; fi; }
site_commits() { git --git-dir="$fx/origin.git" log --format=%s "$main0..main" | grep -c '^\[site\]' || true; }

old() {   # $1 receipt: received 8 days ago, first claimed by c20260101... (the week rule: block rejects it now)
  jq --argjson s "$1" --arg at "$(ago $(( 8 * 86400 )))" 'map(if .seq == $s then . + {receivedAt: $at, claims: ["c20260101000000123"]} else . end)' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
}
dels() { jq -s '[.[] | select(.method == "DELETE")] | length' "$MOCK_LF/calls.log"; }
dtime() { jq -s --arg b "$1" '[.[] | select(.method == "POST" and (.path | startswith("/v1/batches/" + $b + "/renew"))) | .t]' "$MOCK_LF/calls.log"; }
setc() {   # $1 receipt, $2 its content (printf %b: \r kept): the content, gitBlob and sha256 replaced
  local c b h; c=$(printf '%b' "$2"; printf x); c=${c%x}
  b=$(printf '%s' "$c" | git hash-object --stdin); h=$(printf '%s' "$c" | sha256sum | cut -d' ' -f1)
  jq --argjson s "$1" --arg c "$c" --arg b "$b" --arg h "$h" 'map(if .seq == $s then . + {content: $c, gitBlob: $b, sha256: $h} else . end)' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
}
cbids() { jq -r .client_batch_id "$MOCK_LF/posts.log" | sort | uniq -c | awk '{ print $2 "x" $1 }' | tr '\n' ' '; }
# recovered: the batch r_recover found for a POST whose answer was lost (the mock numbers batches across cases)
recovered() { grep -oE 'batch b_[0-9]+ on the checking server \(client_batch_id [^,]*, its POST.s answer lost\)' "$fx/err" | grep -oE 'b_[0-9]+' | head -1; }
deleted() { [[ -n $1 ]] && jq -e --arg b "$1" 'select(.method == "DELETE" and (.path | test("^/v1/batches/" + $b + "([?]|$)")))' "$MOCK_LF/calls.log" > /dev/null; }
# nl <seq>: whether the report of <seq> carries needsLocal (1) or not (0)
nl() { jq -r --argjson s "$1" 'select(.seq == $s) | if .needsLocal == true then 1 else 0 end' "$MOCK_SITE/reports.log" 2>/dev/null | tail -1; }

# 1. The claim sized to the server's room; the whole claim sent at once, in receipt order, with the queue fields; the
# server's acceptance lands (land), nothing checked here; the requests signed.
if want 1; then
setup; echo 3 > "$MOCK_LF/room"
claim <<'EOF'
11 proofs/s2.lean alice p-s2
12 proofs/s3.lean bob p-s3
13 statements/n1.lean carol n1
EOF
SITE_REMOTE_ACCEPT=land run || fail "land: $(tail -5 "$fx/err")"
jq -e 'select(.action == "claim" and .n == 3)' "$MOCK_SITE/requests.log" > /dev/null || fail "capacity-sized claim: $(grep claim "$MOCK_SITE/requests.log")"
cl=$(grep -oE 'claim c[0-9]+' "$fx/err" | head -1 | cut -d' ' -f2)
p1=$(head -1 "$MOCK_LF/posts.log")
[[ $(jq -r '.client_batch_id' <<< "$p1") == "$cl-r1-p1" && $(jq -r '.try_timeout_s' <<< "$p1") == 1800 && $(jq -r '.lease_s' <<< "$p1") == 900 &&
   $(jq -r '.oma_commit' <<< "$p1") == "$main0" && $(jq -r '.files | length' <<< "$p1") == 3 ]] || fail "the POST: $p1"
jq -e '[.files[].order] as $o | ($o == ($o | sort)) and ($o | all(. > 1700000000000000 and . < 9000000000000000000)) and ([.files[].id] == ["s11","s12","s13"])' <<< "$p1" > /dev/null || fail "order keys: $p1"
[[ $(jq -r '.files[0].order % 1000' <<< "$p1") == 11 ]] || fail "order key: seq mod 1000"
[[ $(reported 11) == landed* && $(reported 12) == landed* && $(reported 13) == landed* ]] || fail "land: $(cat "$MOCK_SITE/reports.log")"
(( $(local_checks) == 0 )) || fail "land: checked here too: $(cat "$fx/calls")"
! jq -e 'select(.auth != true)' "$MOCK_LF/calls.log" > /dev/null || fail "an unsigned or badly signed request"
(( $(wc -l < "$MOCK_LF/posts.log") == 1 )) || fail "more than one POST"

fi
# 2. Room 0: no ordinary claim (only one of the files that need a check with Lean on a runner, needsLocalOnly: none
# here, case 82). A full queue (429) at the POST: every file back, keeping its place, nothing checked here.
if want 2; then
setup; echo 0 > "$MOCK_LF/room"; echo "21 proofs/s2.lean alice p-s2" | claim
run || fail "room 0: $(tail -5 "$fx/err")"
! jq -e 'select(.action == "claim" and .needsLocalOnly != true)' "$MOCK_SITE/requests.log" > /dev/null && grep -q "the site's queue is empty" "$fx/err" &&
  (( $(local_checks) == 0 )) || fail "room 0: claimed: $(grep claim "$MOCK_SITE/requests.log")"
setup; echo full > "$MOCK_LF/full"
printf '%s\n' "22 proofs/s2.lean alice p-s2" "23 proofs/s3.lean bob p-s3" | claim
SITE_REMOTE_429_TRIES=2 run; (( RC == 7 )) || fail "429: exit $RC (want 7: back off): $(tail -5 "$fx/err")"
[[ $(reported 22) == "defer the checking server's queue is full: tried again" && $(reported 23) == defer* ]] || fail "429: $(reported 22) / $(reported 23)"
(( $(wc -l < "$MOCK_LF/posts.log") == 2 && $(local_checks) == 0 )) || fail "429: posts $(wc -l < "$MOCK_LF/posts.log"), local $(local_checks)"
! jq -e 'select(.seq == 22 and .keep)' "$MOCK_SITE/reports.log" > /dev/null || fail "429: a keep"
# (a 429 that clears: the same client_batch_id posted again, accepted)
setup; echo 1 > "$MOCK_LF/full"; echo "24 proofs/s2.lean alice p-s2" | claim
SITE_REMOTE_ACCEPT=land run || fail "429 once: $(tail -5 "$fx/err")"
[[ $(reported 24) == landed* && $(jq -r .client_batch_id "$MOCK_LF/posts.log" | sort -u | wc -l) == 1 ]] || fail "429 once: $(reported 24)"

fi
# 3. A timeout on the server: the second-try rule (first: back with slow, no try used); the claim's other files land.
# The second try (slow >= 1) is never sent (round 11, Codex 2): main's check alone, here (one a claim).
if want 3; then
setup
printf '%s\n' "31 statements/t1.lean alice slowpoke" "32 proofs/s2.lean bob p-s2" | claim
SITE_REMOTE_ACCEPT=land run || fail "timeout: $(tail -5 "$fx/err")"
jq -e 'select(.seq == 31 and .outcome == "defer" and .slow == true and (.reason | startswith("second try:")))' "$MOCK_SITE/reports.log" > /dev/null || fail "timeout, first: $(reported 31)"
[[ $(reported 32) == landed* ]] && (( $(local_checks) == 0 )) || fail "timeout, first: others $(reported 32), local $(local_checks)"
setup; echo "33 statements/t1.lean alice slowpoke" | claim; slow 33 1
SITE_REMOTE_ACCEPT=land run || fail "timeout, second: $(tail -5 "$fx/err")"
[[ $(reported 33) == landed* && $(local_checks) == 1 && $(posts) == 0 ]] && grep -q "statements/t1.lean: checked alone (slow 1" "$fx/err" ||
  fail "timeout, second: $(reported 33), local $(local_checks), posts $(posts)"

fi
# 4. Faults: another fault goes back (no try used, no keep); a lint fault is checked here (the official lint);
# SITE_REMOTE_FAULT=local: the fault is checked here too. A rejection is final, with its Lean error line.
if want 4; then
setup
printf '%s\n' "41 statements/f1.lean alice flaky" "42 statements/f2.lean bob lintbad" "43 statements/f3.lean carol rejectme" | claim
SITE_REMOTE_ACCEPT=land run || fail "faults: $(tail -5 "$fx/err")"
[[ $(reported 41) == "defer the checking server could not check it (leanfast: server crash): tried again" && $(flags 41) == runnerFault ]] || fail "fault: $(reported 41) [$(flags 41)]"
[[ $(reported 42) == landed* && $(cat "$fx/calls") == statements/f2.lean ]] || fail "lint fault: $(reported 42) / $(cat "$fx/calls" 2>/dev/null)"
[[ $(reported 43) == "rejected Lean error: Main.lean:3:1: error: unknown identifier 'foo'" ]] || fail "rejected: $(reported 43)"
setup; echo "44 statements/f1.lean alice flaky" | claim
SITE_REMOTE_FAULT=local SITE_REMOTE_ACCEPT=land run || fail "fault local: $(tail -5 "$fx/err")"
[[ $(reported 44) == landed* && $(local_checks) == 1 ]] || fail "fault local: $(reported 44), local $(local_checks)"

fi
# 5. Waves: the fast files land (and are reported) while a straggler still runs; the straggler lands in a later commit.
if want 5; then
setup; echo 8 > "$MOCK_LF/delay"
printf '%s\n' "51 statements/w1.lean alice straggler" "52 proofs/s2.lean bob p-s2" "53 proofs/s3.lean carol p-s3" | claim
SITE_REMOTE_ACCEPT=land BATCH_WAVE_SECONDS=2 run || fail "waves: $(tail -5 "$fx/err")"
[[ $(reported 51) == landed* && $(reported 52) == landed* && $(reported 53) == landed* ]] || fail "waves: $(cat "$MOCK_SITE/reports.log")"
(( $(site_commits) == 2 )) || fail "waves: $(site_commits) landing commits (want 2)"
first=$(git --git-dir="$fx/origin.git" log --reverse --format=%H "$main0..main" | head -1)
[[ $(git --git-dir="$fx/origin.git" diff --name-only "$main0" "$first" | sort | tr '\n' ' ') == "proofs/s2.lean proofs/s3.lean " ]] || fail "waves: the first wave"
[[ $(jq -r 'select(.seq == 52) | .claim' "$MOCK_SITE/reports.log" | head -1) != "" ]] &&
  awk '/"seq": 52/ { a = NR } /"seq": 51/ { b = NR } END { exit !(a && b && a < b) }' "$MOCK_SITE/reports.log" || fail "waves: not reported before the straggler"
grep -q "wave: reported 2 decided files" "$fx/err" || fail "waves: no wave report"
# 5b. Fewer, bigger pushes (SITE_WAVE_SECONDS / SITE_WAVE_MIN_SECONDS, 9 Dec: a claim pushed 1-3 files every ~150 s):
# with neither wave due, the fast files wait for the straggler and all land in ONE commit at the end
setup; echo 8 > "$MOCK_LF/delay"
printf '%s\n' "54 statements/w1.lean alice straggler" "55 proofs/s2.lean bob p-s2" "56 proofs/s3.lean carol p-s3" | claim
SITE_REMOTE_ACCEPT=land BATCH_WAVE_SECONDS=3600 SITE_WAVE_MIN_SECONDS=3600 run || fail "5b: $(tail -5 "$fx/err")"
[[ $(reported 54) == landed* && $(reported 55) == landed* && $(reported 56) == landed* ]] || fail "5b: $(cat "$MOCK_SITE/reports.log")"
(( $(site_commits) == 1 )) || fail "5b: $(site_commits) landing commits (want 1)"
! grep -q "wave: reported" "$fx/err" || fail "5b: a wave before the end: $(grep 'wave:' "$fx/err" | head -2)"

fi
# 6. A statement and its proof in one submission: the statement is sent first and lands; its proof is sent in a later
# round, on the landing commit, and lands after it.
if want 6; then
setup
printf '%s\n' "61 statements/n6.lean alice n6" "62/s61 proofs/n6.lean alice p-n6" | claim
SITE_REMOTE_ACCEPT=land BATCH_WAVE_SECONDS=1 run || fail "statement+proof: $(tail -5 "$fx/err")"
[[ $(reported 61) == landed* && $(reported 62) == landed* ]] || fail "statement+proof: $(reported 61) / $(reported 62)"
(( $(wc -l < "$MOCK_LF/posts.log") == 2 )) || fail "statement+proof: $(wc -l < "$MOCK_LF/posts.log") POSTs"
st=$(jq -r 'select(.files[0].path == "statements/n6.lean") | .oma_commit' "$MOCK_LF/posts.log"); pr=$(jq -r 'select(.files[0].path == "proofs/n6.lean") | .oma_commit' "$MOCK_LF/posts.log")
[[ $st == "$main0" && $pr == "$(reported 61 | cut -d' ' -f2)" ]] || fail "statement+proof: the proof sent on $pr (the statement landed in $(reported 61))"
# (6b) with SITE_WAVE_SECONDS / SITE_WAVE_MIN_SECONDS far off: the proof waits for its statement, so the wave that
# lands the statement is not held back (r_depwait): both land in this run
setup
printf '%s\n' "63 statements/n6.lean alice n6" "64/s63 proofs/n6.lean alice p-n6" | claim
SITE_REMOTE_ACCEPT=land BATCH_WAVE_SECONDS=3600 SITE_WAVE_MIN_SECONDS=3600 run || fail "6b: $(tail -5 "$fx/err")"
[[ $(reported 63) == landed* && $(reported 64) == landed* ]] || fail "6b: the proof did not follow its statement: $(reported 63) / $(reported 64)"

fi
# 7. The default (SITE_REMOTE_ACCEPT=check): the server's rejection is final, its acceptance is checked here (the
# official verdict) in the phase flow, a proof with its statement in the claim is checked here only.
if want 7; then
setup
printf '%s\n' "71 statements/n7.lean alice n7" "72/s71 proofs/n7.lean alice p-n7" "73 proofs/s2.lean bob rejectme" "74 proofs/s3.lean carol p-s3" | claim
run || fail "check mode: $(tail -5 "$fx/err")"
[[ $(reported 71) == landed* && $(reported 72) == landed* && $(reported 74) == landed* && $(reported 73) == "rejected Lean error"* ]] ||
  fail "check mode: $(cat "$MOCK_SITE/reports.log")"
[[ $(sort "$fx/calls" | tr '\n' ' ') == "proofs/n7.lean proofs/s3.lean statements/n7.lean " ]] || fail "check mode: checked here: $(sort "$fx/calls" | tr '\n' ' ')"
[[ $(jq -r '[.files[].path] | join(" ")' "$MOCK_LF/posts.log") == "statements/n7.lean proofs/s2.lean proofs/s3.lean" ]] || fail "check mode: sent $(jq -c '[.files[].path]' "$MOCK_LF/posts.log")"
(( $(site_commits) == 1 )) || fail "check mode: $(site_commits) commits"

fi
# 8. The server checked against a main older than the one the file was sent on: checked again, keeping its place.
if want 8; then
setup; echo "81 proofs/s2.lean alice p-s2" | claim
echo s5 > "$fx/seed/statements/s5.lean"; git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm newer; git -C "$fx/seed" push -q "file://$fx/origin.git" main
echo "$main0" > "$MOCK_LF/env"
SITE_REMOTE_ACCEPT=land run || fail "older env: $(tail -5 "$fx/err")"
[[ $(reported 81) == "defer the checking server checked it against an older main than this claim needs"* ]] || fail "older env: $(reported 81)"

fi
# 7b. check: a straggler is not waited for past SITE_REMOTE_WAIT_MAX: checked here (its batch cancelled on the server)
# (round 4: SITE_REMOTE_WAIT_MAX 6, not 2: a long-poll is started only with a wait of 3 s or more within the budget)
if want 7b; then
setup; echo 8 > "$MOCK_LF/delay"
printf '%s\n' "75 proofs/s2.lean alice straggler" "76 proofs/s3.lean bob rejectme" | claim
SITE_REMOTE_WAIT_MAX=6 run || fail "check straggler: $(tail -5 "$fx/err")"
[[ $(reported 75) == landed* && $(reported 76) == "rejected Lean error"* && $(cat "$fx/calls") == proofs/s2.lean ]] || fail "check straggler: $(reported 75) / $(reported 76)"
jq -e 'select(.method == "DELETE")' "$MOCK_LF/calls.log" > /dev/null || fail "check straggler: its batch not cancelled"

fi
# 9. Not configured (no SITE_REMOTE_WAVES): the server is never asked; checked here, as before.
if want 9; then
setup; echo "91 proofs/s2.lean alice p-s2" | claim
SITE_REMOTE_WAVES=0 run || fail "off: $(tail -5 "$fx/err")"
[[ $(reported 91) == landed* && $(local_checks) == 1 && ! -s $MOCK_LF/calls.log ]] || fail "off: $(reported 91), local $(local_checks)"

# --- the reviews' findings (Codex, Antigravity): one case each --------------------------------------------------------

fi
# 10. (room vs claim) A claim bigger than the server's limit: sent in parts that fit the room, never a POST over
# limit_queued_all, each part with its own client_batch_id; and parts that wait for room (capacity 0) are sent later.
if want 10; then
setup; echo 2 > "$MOCK_LF/limit"; printf '2\n0\n0\n1\n1\n' > "$MOCK_LF/rooms"
printf '%s\n' "101 statements/k1.lean alice k1" "102 statements/k2.lean bob k2" "103 statements/k3.lean carol k3" \
  "104 statements/k4.lean dan k4" "105 statements/k5.lean erin k5" | claim
SITE_REMOTE_ACCEPT=land SITE_REMOTE_ROOM_SECONDS=1 run || fail "parts: $(tail -5 "$fx/err")"
for s in 101 102 103 104 105; do [[ $(reported "$s") == landed* ]] || fail "parts: $s $(reported "$s")"; done
jq -e 'select(.files | length > 2)' "$MOCK_LF/posts.log" > /dev/null && fail "parts: a POST over the limit"
[[ ! -s $MOCK_LF/refused.log ]] || fail "parts: refused for the limit: $(cat "$MOCK_LF/refused.log")"
(( $(posts) >= 3 && $(jq -r .client_batch_id "$MOCK_LF/posts.log" | sort -u | wc -l) == $(posts) )) || fail "parts: $(jq -c '[.client_batch_id, (.files | length)]' "$MOCK_LF/posts.log")"
grep -q "has no room now" "$fx/err" || fail "parts: never waited for room"
jq -r .client_batch_id "$MOCK_LF/posts.log" | grep -qE -- '-r[0-9]+-p2$' || fail "parts: no second part in a round"

fi
# 11. (liveness, leases) A long wait that is not polling (429 sleeps: 7 x 5 s) while a straggler runs: the server is
# not taken for lost (SITE_REMOTE_LOST_SECONDS 30), the straggler's result lands. The batches' leases are renewed at
# least every lease_s / 3 (SITE_REMOTE_LEASE 60: every 20 s).
if want 11; then
setup; echo 40 > "$MOCK_LF/delay"; echo 1 > "$MOCK_LF/fullskip"; echo 7 > "$MOCK_LF/full"; printf '2\n1\n1\n' > "$MOCK_LF/rooms"
printf '%s\n' "111 statements/l1.lean alice straggler-l1" "112 statements/l2.lean bob l2" | claim
SITE_REMOTE_ACCEPT=land SITE_REMOTE_LOST_SECONDS=30 SITE_REMOTE_429_TRIES=10 SITE_REMOTE_LEASE=60 run || fail "liveness: $(tail -5 "$fx/err")"
[[ $(reported 111) == landed* && $(reported 112) == landed* ]] || fail "liveness: $(reported 111) / $(reported 112)"
! grep -q "has not answered" "$fx/err" || fail "liveness: taken for lost"
jq -e 'select(.method == "POST" and (.path | test("/renew")))' "$MOCK_LF/calls.log" > /dev/null || fail "lease: never renewed"

fi
# 12. (lifecycle) The claim's lease lapsed at the first wave: polling stops, the straggler goes back, its batch is
# cancelled. A DELETE that fails is tried 3 times and logged, then 3 times more at the exit (round 2, H), and what is
# still open is logged. A run killed mid-way cancels its batches (EXIT trap).
if want 12; then
setup; echo 30 > "$MOCK_LF/delay"; : > "$MOCK_SITE/lapsed"; : > "$MOCK_LF/deletefail"
printf '%s\n' "121 statements/m1.lean alice straggler-m1" "122 statements/m2.lean bob m2" | claim
SITE_REMOTE_ACCEPT=land BATCH_WAVE_SECONDS=1 run || fail "lapsed: $(tail -5 "$fx/err")"
grep -q "the claim's landing stopped" "$fx/err" || fail "lapsed: polling went on: $(tail -5 "$fx/err")"
(( $(jq -s '[.[] | select(.method == "DELETE")] | length' "$MOCK_LF/calls.log") == 6 )) && grep -q "could not cancel batch" "$fx/err" && grep -q "batches still open on the checking server" "$fx/err" || fail "lapsed: DELETE tries $(jq -s '[.[] | select(.method == "DELETE")] | length' "$MOCK_LF/calls.log")"
setup; echo 30 > "$MOCK_LF/delay"; echo "123 statements/m3.lean alice straggler-m3" | claim
( WS="$fx/ws" BC="$fx/bc" LANES=2 SITE_REMOTE_ACCEPT=land exec bash "$fx/repo/tools/site_batch.sh" > "$fx/out" 2> "$fx/err" ) & kp=$!
until_polled 20; kill -TERM "$kp"; wait "$kp" 2>/dev/null
jq -e 'select(.method == "DELETE")' "$MOCK_LF/calls.log" > /dev/null || fail "killed: its batch not cancelled"

fi
# 13. (signatures) Requests in the same second never share a signature (a random nonce in the signed target: the mock
# refuses a replay, as the gateway); a 401 is retried once with a fresh signature; 202 is returned as 202.
if want 13; then
setup
cps=(); for k in 1 2 3 4 5 6; do python3 -I "$fx/repo/tools/leanfast.py" capacity > "$fx/cap.$k" & cps+=($!); done; wait "${cps[@]}"
for k in 1 2 3 4 5 6; do [[ $(jq -r .status "$fx/cap.$k") == 200 ]] || fail "same second: $(cat "$fx/cap.$k")"; done
! jq -e 'select(.replay)' "$MOCK_LF/calls.log" > /dev/null || fail "a replayed signature"
echo 1 > "$MOCK_LF/auth401"
[[ $(python3 -I "$fx/repo/tools/leanfast.py" capacity | jq -r .status) == 200 ]] || fail "401: not retried"
printf 'theorem x : True := trivial\n' > "$fx/x.lean"; printf 's1\tstatements/x.lean\t1\t%s\n' "$fx/x.lean" > "$fx/man"
[[ $(python3 -I "$fx/repo/tools/leanfast.py" submit "$fx/man" --commit "$main0" | jq -r .status) == 202 ]] || fail "202 not kept"

fi
# 14. (infra deferrals bounded; back-off) The server refuses every POST (503): the files go back, no try used, and the
# run exits 7 (the loop backs off); a file past its week of tries is rejected, saying so. SITE_REMOTE_FAULT=local: they
# are checked here instead. An env_commit that is malformed: back, bounded the same way.
if want 14; then
setup; : > "$MOCK_LF/down"
printf '%s\n' "141 proofs/s2.lean alice p-s2" "142 proofs/s3.lean bob p-s3" | claim; old 142
SITE_REMOTE_ACCEPT=land run; (( RC == 7 )) || fail "down: exit $RC (want 7)"
[[ $(reported 141) == "defer the checking server did not take the files (HTTP 503"* && $(reported 142) == "rejected the checking server did not take the files"*"(waited a week)" ]] || fail "down: $(reported 141) / $(reported 142)"
# (round 4: 3 tries, then the part's client_batch_id once more at the end, r_recover: a 503 does not say no batch was made.
# Round 5: kept until it is resolved: 3 tries at the end of the checks, 3 more at the exit, then logged as unresolved)
(( $(posts) == 9 && $(jq -r .client_batch_id "$MOCK_LF/posts.log" | sort -u | wc -l) == 1 && $(local_checks) == 0 )) || fail "down: posts $(posts), local $(local_checks)"
setup; : > "$MOCK_LF/down"; echo "143 proofs/s2.lean alice p-s2" | claim
SITE_REMOTE_FAULT=local SITE_REMOTE_ACCEPT=land run || fail "down, local: exit $RC"
[[ $(reported 143) == landed* && $(local_checks) == 1 ]] || fail "down, local: $(reported 143), local $(local_checks)"
setup; echo nonsense > "$MOCK_LF/env"; printf '%s\n' "144 proofs/s2.lean alice p-s2" "145 proofs/s3.lean bob p-s3" | claim; old 145
SITE_REMOTE_ACCEPT=land run || fail "bad env: exit $RC"
[[ $(reported 144) == "defer the checking server did not say which main"* && $(reported 145) == rejected*"(waited a week)" ]] || fail "bad env: $(reported 144) / $(reported 145)"

fi
# 15. (env_commit blob rule) The server checked the proof against a statement other than the one on main (main:
# A, env_commit: B, a commit of main since replaced by A again): it does not land; it is checked again.
if want 15; then
setup; echo "151 proofs/s2.lean alice p-s2" | claim
echo "s2 changed" > "$fx/seed/statements/s2.lean"; git -C "$fx/seed" commit -qam m1; git -C "$fx/seed" rev-parse HEAD > "$MOCK_LF/env"
echo "s2" > "$fx/seed/statements/s2.lean"; git -C "$fx/seed" commit -qam m2
echo "git -C '$fx/seed' push -q 'file://$fx/origin.git' main" > "$MOCK_LF/onpost"
SITE_REMOTE_ACCEPT=land run || fail "blob rule: $(tail -5 "$fx/err")"
[[ $(reported 151) == "defer a prerequisite of it on main is not the one the checking server checked it against"* && $(site_commits) == 0 ]] || fail "blob rule: $(reported 151)"
# (a statement that reached main after the claim began, while its proof was checked: the server saw it, START did not;
# the proof does not land now: the next claim decides it, the filed-early rule included)
setup; echo "152 proofs/s9.lean alice p-s9" | claim
git -C "$fx/seed" checkout -q -b envc; echo "s9" > "$fx/seed/statements/s9.lean"; git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm envc
git -C "$fx/seed" checkout -q main; git -C "$fx/seed" rev-parse envc > "$MOCK_LF/env"
echo "git -C '$fx/seed' push -q 'file://$fx/origin.git' envc:main" > "$MOCK_LF/onpost"
SITE_REMOTE_ACCEPT=land run || fail "blob rule, START: $(tail -5 "$fx/err")"
[[ $(reported 152) == "defer a prerequisite of it reached main after this claim began"* && $(site_commits) == 0 ]] || fail "blob rule, START: $(reported 152)"

fi
# 16. (wave report) A wave's outcome the site did not record (ok: false) is sent again in the last report; a last
# report with nothing left is not sent.
if want 16; then
setup; echo 8 > "$MOCK_LF/delay"; echo 162 > "$MOCK_SITE/notrecorded"
printf '%s\n' "161 statements/w6.lean alice straggler-w6" "162 proofs/s2.lean bob p-s2" | claim
SITE_REMOTE_ACCEPT=land BATCH_WAVE_SECONDS=2 run || fail "not recorded: $(tail -5 "$fx/err")"
[[ $(reported 162) == landed* && $(reported 161) == landed* ]] || fail "not recorded: $(reported 162)"
! jq -e 'select(.action == "report" and .results == 0)' "$MOCK_SITE/requests.log" > /dev/null || fail "an empty report"
setup; echo "163 proofs/s2.lean alice p-s2" | claim
SITE_REMOTE_ACCEPT=land run; ! jq -e 'select(.action == "report" and .results == 0)' "$MOCK_SITE/requests.log" > /dev/null || fail "an empty report (one wave)"

fi
# 17. (lost batches) The server no longer knows the batch (404): its files go back. The batch ended with a file that
# had no event: its result read from GET /v1/batches/{id}.
if want 17; then
setup; : > "$MOCK_LF/gone"; echo "171 proofs/s2.lean alice p-s2" | claim
SITE_REMOTE_ACCEPT=land run || fail "404: $(tail -5 "$fx/err")"
[[ $(reported 171) == "defer the checking server lost its batch: tried again" ]] || fail "404: $(reported 171)"
setup; printf '%s\n' "172 proofs/s2.lean alice silent-s2" "173 proofs/s3.lean bob p-s3" | claim
SITE_REMOTE_ACCEPT=land run || fail "no event: $(tail -5 "$fx/err")"
[[ $(reported 172) == landed* && $(reported 173) == landed* && $(local_checks) == 0 ]] || fail "no event: $(reported 172) / $(reported 173)"
jq -e 'select(.method == "GET" and (.path | test("^/v1/batches/[^/?]+[?]")))' "$MOCK_LF/calls.log" > /dev/null || fail "no event: the batch not read"
# (round 10, finding 1) Every terminal state is read from the batch, a job cancelled and one without a verdict
# included: a queued job its lease cancelled (never started: started_at null) and a running job a batch DELETE
# cancelled (started, no event) never reached a verdict for the server's sake: r_infra, no runnerFault; a job that ran
# and failed with no verdict (started_at set): a runner failure.
setup; printf '%s\n' "174 proofs/s2.lean alice silent-leaseexp-s2" "175 proofs/s3.lean bob silent-ranempty-s3" "176 statements/c6.lean carol cancelrun-c6" "177 statements/c7.lean dave fine-c7" | claim
SITE_REMOTE_ACCEPT=land run || fail "status, terminal: $(tail -5 "$fx/err")"
[[ $(reported 174) == "defer the checking server did not run its check (lease expired): tried again" && -z $(flags 174) ]] || fail "status, lease: $(reported 174) [$(flags 174)]"
[[ $(reported 175) == "defer its check on the checking server ended without a verdict (none): tried again" && $(flags 175) == runnerFault ]] || fail "status, ran: $(reported 175) [$(flags 175)]"
[[ $(reported 176) == "defer the checking server did not run its check (cancelled): tried again" && -z $(flags 176) ]] || fail "status, cancelled running: $(reported 176) [$(flags 176)]"
[[ $(reported 177) == landed* && $(local_checks) == 0 ]] || fail "status, terminal: $(reported 177), local $(local_checks)"
grep -q "proofs/s2.lean: its result read from the batch (no event for it; job cancelled)" "$fx/err" &&
  grep -q "proofs/s3.lean: its result read from the batch (no event for it; job failed)" "$fx/err" || fail "status, terminal: not read from the batch"

fi
# 18. (land needs parity) An accept without the parity fields, or with a sorry in its log, is checked here.
if want 18; then
setup; printf '%s\n' "181 proofs/s2.lean alice noparity-s2" "182 proofs/s3.lean bob sorrywarn-s3" | claim
SITE_REMOTE_ACCEPT=land run || fail "parity: $(tail -5 "$fx/err")"
[[ $(reported 181) == landed* && $(reported 182) == "rejected uses sorry" && $(local_checks) == 2 ]] || fail "parity: $(reported 181) / $(reported 182), local $(local_checks)"

fi
# 19. (timeout phases) A timeout outside Lean (the module build lock) is the server's: back, no slow, no try used.
if want 19; then
setup; echo "191 statements/t9.lean alice slowbuild" | claim
SITE_REMOTE_ACCEPT=land run || fail "build timeout: $(tail -5 "$fx/err")"
[[ $(reported 191) == "defer the checking server ran out of time before its Lean check ended (build"* && $(flags 191) == runnerFault ]] || fail "build timeout: $(reported 191) [$(flags 191)]"
! jq -e 'select(.seq == 191 and .slow)' "$MOCK_SITE/reports.log" > /dev/null || fail "build timeout: counted as slow"

fi
# 20. (prerequisites) A catalogue problem's proof (no statements/ file on main) lands from the server. A proof whose
# statement in the claim is checked here (a lint fault) is checked here after it, not sent back.
if want 20; then
setup; echo "201 proofs/fc1.lean alice p-fc1" | claim
SITE_REMOTE_ACCEPT=land run || fail "catalogue: $(tail -5 "$fx/err")"
[[ $(reported 201) == landed* && $(local_checks) == 0 ]] || fail "catalogue: $(reported 201), local $(local_checks)"
setup; printf '%s\n' "202 statements/n20.lean alice lintbad-n20" "203/s202 proofs/n20.lean alice p-n20" | claim
SITE_REMOTE_ACCEPT=land run || fail "local prerequisite: $(tail -5 "$fx/err")"
[[ $(reported 202) == landed* && $(reported 203) == landed* && $(local_checks) == 2 && $(posts) == 1 ]] || fail "local prerequisite: $(reported 202) / $(reported 203), local $(local_checks)"

fi
# 21. (chains) In any order of the claim: a statement checked here takes its reduction and the reduction's proof with
# it (one settle); a three-level chain from the server lands round by round; a prerequisite in the claim that is
# rejected rejects its dependent (plan()'s rule), which is never sent.
if want 21; then
setup; printf '%s\n' "211/sC proofs/c1.R1.H1.lean alice p-c1" "212/sC reductions/c1.R1.lean alice r-c1" "213/sC statements/c1.lean alice lintbad-c1" | claim
SITE_REMOTE_ACCEPT=land run || fail "chain here: $(tail -5 "$fx/err")"
[[ $(reported 211) == landed* && $(reported 212) == landed* && $(reported 213) == landed* && $(local_checks) == 3 && $(posts) == 1 ]] ||
  fail "chain here: $(reported 211) / $(reported 212) / $(reported 213), local $(local_checks), posts $(posts)"
setup; printf '%s\n' "214/sD statements/c2.lean alice s-c2" "215/sD reductions/c2.R1.lean alice r-c2" "216/sD proofs/c2.R1.H1.lean alice p-c2" | claim
SITE_REMOTE_ACCEPT=land BATCH_WAVE_SECONDS=1 run || fail "chain: $(tail -5 "$fx/err")"
[[ $(reported 214) == landed* && $(reported 215) == landed* && $(reported 216) == landed* && $(posts) == 3 && $(local_checks) == 0 ]] ||
  fail "chain: $(reported 214) / $(reported 215) / $(reported 216), posts $(posts), local $(local_checks)"
setup; printf '%s\n' "217/sE statements/c3.lean alice rejectme" "218/sE proofs/c3.lean alice p-c3" | claim
SITE_REMOTE_ACCEPT=land run || fail "rejected prerequisite: $(tail -5 "$fx/err")"
[[ $(reported 218) == "rejected its prerequisite statements/c3.lean in this claim was not merged" && $(jq -s '[.[].files[]] | length' "$MOCK_LF/posts.log") == 1 ]] || fail "rejected prerequisite: $(reported 218)"

# --- round 2 of the reviews (A-P in RESPONSES.md, "Round 2"): one case each ---------------------------------------

fi
# 22. (A) A statement's server log mentions sorry (a placeholder, as statements hold): it lands from the server, and its
# proof after it; nothing is checked here.
if want 22; then
setup; printf '%s\n' "221/sA statements/a1.lean alice sorrywarn-a1" "222/sA proofs/a1.lean alice p-a1" | claim
SITE_REMOTE_ACCEPT=land BATCH_WAVE_SECONDS=1 run || fail "A: $(tail -5 "$fx/err")"
[[ $(reported 221) == landed* && $(reported 222) == landed* && $(local_checks) == 0 ]] || fail "A: $(reported 221) / $(reported 222), local $(local_checks)"

fi
# 23. (B) Waiting for room never holds up a wave: the file accepted lands (and is reported) while the next waits.
if want 23; then
setup; { printf '2\n1\n'; for _ in $(seq 1 12); do echo 0; done; echo 1; } > "$MOCK_LF/rooms"
printf '%s\n' "231 statements/b1.lean alice b1" "232 statements/b2.lean bob b2" | claim
SITE_REMOTE_ACCEPT=land SITE_REMOTE_ROOM_SECONDS=1 run || fail "B: $(tail -5 "$fx/err")"
[[ $(reported 231) == landed* && $(reported 232) == landed* ]] || fail "B: $(reported 231) / $(reported 232)"
(( $(site_commits) == 2 )) && grep -q "wave: reported 1 decided files" "$fx/err" || fail "B: $(site_commits) landing commits, no wave while waiting for room"
first=$(git --git-dir="$fx/origin.git" log --reverse --format=%H "$main0..main" | head -1)
[[ $(git --git-dir="$fx/origin.git" diff --name-only "$main0" "$first") == statements/b1.lean ]] || fail "B: the first wave"

fi
# 24. (C) A wave's row missing from the site's answer (not acknowledged) is sent again by the last report.
if want 24; then
setup; echo 8 > "$MOCK_LF/delay"; echo 242 > "$MOCK_SITE/omitrows"
printf '%s\n' "241 statements/c4.lean alice straggler-c4" "242 proofs/s2.lean bob p-s2" | claim
SITE_REMOTE_ACCEPT=land BATCH_WAVE_SECONDS=2 run || fail "C: $(tail -5 "$fx/err")"
[[ $(reported 242) == landed* && $(reported 241) == landed* ]] || fail "C: $(reported 242) / $(reported 241)"
grep -q "not recorded (the next report sends them again): \[242\]" "$fx/err" || fail "C: the missing row not noticed"

fi
# 25. (D) A rejection checked against a statement other than the one meant (main: A at START, env_commit: B, on main):
# checked again, never rejected.
if want 25; then
setup; echo "251 proofs/s2.lean alice rejectme-s2" | claim
echo "s2 changed" > "$fx/seed/statements/s2.lean"; git -C "$fx/seed" commit -qam m1; git -C "$fx/seed" rev-parse HEAD > "$MOCK_LF/env"
echo "git -C '$fx/seed' push -q 'file://$fx/origin.git' main" > "$MOCK_LF/onpost"
SITE_REMOTE_ACCEPT=land run || fail "D: $(tail -5 "$fx/err")"
[[ $(reported 251) == "defer a prerequisite the checking server checked it against is not the one this claim meant: checked again" ]] || fail "D: $(reported 251)"

fi
# 26. (E) Renewals by wall clock: the server's renew calls hang (30 s each, cut at 10 s), yet the site's claim is
# renewed on time (SITE_RENEW_SECONDS 60); a batch that ended is no longer renewed.
if want 26; then
setup; echo 75 > "$MOCK_LF/delay"; echo 30 > "$MOCK_LF/renewslow"; printf '2\n1\n1\n' > "$MOCK_LF/rooms"
printf '%s\n' "261 statements/e1.lean alice e1" "262 statements/e2.lean bob straggler-e2" | claim
SITE_RENEW_SECONDS=60 SITE_REMOTE_LEASE=60 run || fail "E: $(tail -5 "$fx/err")"
t0=$(jq -s '[.[] | select(.action == "claim") | .t] | min' "$MOCK_SITE/requests.log")
t1=$(jq -s '[.[] | select(.action == "renew") | .t] | min // 1e12' "$MOCK_SITE/requests.log")
python3 -c "import sys; sys.exit(0 if $t1 - $t0 <= 72 else 1)" || fail "E: the site's claim first renewed $(python3 -c "print(int($t1 - $t0))") s after the claim"
mapfile -t bs < <(grep -oE 'files sent to the checking server at once \(batch b_[0-9]+' "$fx/err" | grep -oE 'b_[0-9]+$')
[[ ${#bs[@]} == 2 ]] || fail "E: batches ${bs[*]}"
! jq -e --arg b "${bs[0]:-x}" 'select(.path | startswith("/v1/batches/" + $b + "/renew"))' "$MOCK_LF/calls.log" > /dev/null || fail "E: the ended batch ${bs[0]:-} renewed"
jq -e --arg b "${bs[1]:-x}" 'select(.path | startswith("/v1/batches/" + $b + "/renew"))' "$MOCK_LF/calls.log" > /dev/null || fail "E: ${bs[1]:-} never renewed"

fi
# 27. (F) Every infra deferral is bounded by the week rule: a lost batch, a queue that stays full; a receipt past its
# week is rejected, saying so. (Rebased on 68e6418: a job that ran and gave no verdict is a runner failure, bounded by
# its count (SITE_RUNNER_FAULTS), not the week: past its week it still goes back, with runnerFault; case 67. Round 10:
# a job cancelled never reached Lean: the server's doing, bounded by the week, no runnerFault.)
if want 27; then
setup; echo "271 proofs/s2.lean alice ranempty-s2" | claim; old 271
SITE_REMOTE_ACCEPT=land run || fail "F no verdict: $(tail -5 "$fx/err")"
[[ $(reported 271) == "defer its check on the checking server ended without a verdict (none): tried again" && $(flags 271) == runnerFault ]] || fail "F no verdict: $(reported 271) [$(flags 271)]"
setup; echo "274 proofs/s2.lean alice noverdict-s2" | claim; old 274
SITE_REMOTE_ACCEPT=land run || fail "F cancelled: $(tail -5 "$fx/err")"
[[ $(reported 274) == "rejected the checking server did not run its check (cancelled): tried again (waited a week)" && -z $(flags 274) ]] || fail "F cancelled: $(reported 274) [$(flags 274)]"
setup; : > "$MOCK_LF/gone"; echo "272 proofs/s2.lean alice p-s2" | claim; old 272
SITE_REMOTE_ACCEPT=land run || fail "F lost: $(tail -5 "$fx/err")"
[[ $(reported 272) == "rejected the checking server lost its batch: tried again (waited a week)" ]] || fail "F lost: $(reported 272)"
setup; echo full > "$MOCK_LF/full"; echo "273 proofs/s2.lean alice p-s2" | claim; old 273
SITE_REMOTE_ACCEPT=land SITE_REMOTE_429_TRIES=1 run; (( RC == 7 )) || fail "F full: exit $RC"
[[ $(reported 273) == "rejected the checking server's queue is full: tried again (waited a week)" ]] || fail "F full: $(reported 273)"

fi
# 28. (G) The run's deadline during a dispatch in parts: a part is not sent once a try could not end before it (the
# files go back, keeping their place); what was sent lands. (Round 4: deadline +72, not +73: with +73 the second part
# was still sent when the run started early in a second, as the 8 s POST then ended exactly 65 s before it.)
if want 28; then
setup; echo 8 > "$MOCK_LF/postdelay"; printf '3\n1\n1\n1\n' > "$MOCK_LF/rooms"
printf '%s\n' "281 statements/g1.lean alice g1" "282 statements/g2.lean bob g2" "283 statements/g3.lean carol g3" | claim
SITE_DEADLINE=$(( $(date +%s) + 72 )) SITE_CHECK_MAX=1 SITE_REMOTE_TRY_TIMEOUT=60 SITE_REMOTE_TAIL=5 SITE_REMOTE_MIN_PART=1 SITE_REMOTE_ACCEPT=land run || fail "G: $(tail -5 "$fx/err")"
[[ $(reported 281) == landed* && $(reported 282) == "defer the run's deadline is too near to send it to the checking server: tried again" &&
   $(reported 283) == defer* && $(posts) == 1 ]] || fail "G: $(reported 281) / $(reported 282) / $(reported 283), posts $(posts)"

fi
# 29. (H) A cancel that fails is tried again at the exit (and succeeds there); a 404 is not tried again.
if want 29; then
setup; echo 30 > "$MOCK_LF/delay"; echo 3 > "$MOCK_LF/deletefail"; echo "291 statements/h1.lean alice straggler-h1" | claim
SITE_REMOTE_WAIT_MAX=2 run || fail "H: $(tail -5 "$fx/err")"
(( $(dels) == 4 )) && grep -q "cancelled on the checking server (on a later try)" "$fx/err" && ! grep -q "still open" "$fx/err" || fail "H: DELETEs $(dels)"
setup; echo 30 > "$MOCK_LF/delay"; : > "$MOCK_LF/delete404"; echo "292 statements/h2.lean alice straggler-h2" | claim
SITE_REMOTE_WAIT_MAX=2 run || fail "H 404: $(tail -5 "$fx/err")"
(( $(dels) == 1 )) || fail "H 404: DELETEs $(dels)"

fi
# 30. (I) The claim lapsed at a wave: nothing more is sent and nothing is checked here; the files go back.
if want 30; then
setup; echo 30 > "$MOCK_LF/delay"; : > "$MOCK_SITE/lapsed"
printf '%s\n' "301 statements/i1.lean alice straggler-i1" "302 statements/i2.lean bob i2" "303 statements/i3.lean carol lintbad-i3" | claim
SITE_REMOTE_ACCEPT=land BATCH_WAVE_SECONDS=1 run || fail "I: $(tail -5 "$fx/err")"
[[ $(local_checks) == 0 && $(posts) == 1 && $(reported 303) == "defer the claim's landing stopped before it was checked: tried again" ]] || fail "I: local $(local_checks), posts $(posts), $(reported 303)"

fi
# 31. (J) A Lean timeout whose limit the build cut short (timeout_s 900 < 1500): the server's doing, not a second try.
if want 31; then
setup; echo "311 statements/j1.lean alice slowcut" | claim
SITE_REMOTE_ACCEPT=land run || fail "J: $(tail -5 "$fx/err")"
[[ $(reported 311) == "defer the checking server left its Lean check only 900s of the try"* && $(flags 311) == runnerFault ]] || fail "J: $(reported 311) [$(flags 311)]"
! jq -e 'select(.seq == 311 and .slow)' "$MOCK_SITE/reports.log" > /dev/null || fail "J: counted as slow"

fi
# 32. (K) A POST refused with 413: split down to the file the server refuses (back, bounded; never rejected), the
# others sent; a claim the server refuses whole, before anything was sent, exits 7.
if want 32; then
setup; printf '%s\n' "321 statements/k6.lean alice k6" "322 statements/k7.lean bob toobig-k7" | claim
SITE_REMOTE_ACCEPT=land run || fail "K: exit $RC: $(tail -5 "$fx/err")"
[[ $(reported 321) == landed* && $(reported 322) == "defer the checking server refused to check it (HTTP 413): tried again" && $(posts) == 3 ]] || fail "K: $(reported 321) / $(reported 322), posts $(posts)"
grep -q "error: the checking server refuses statements/k7.lean" "$fx/err" || fail "K: not logged"
setup; echo "323 statements/k8.lean alice toobig-k8" | claim
SITE_REMOTE_ACCEPT=land run; (( RC == 7 )) || fail "K whole: exit $RC (want 7)"

fi
# 33. (L) env_commit not on main (an open pull request's commit that contains the base): neither its accept nor its
# rejection counts; checked again.
if want 33; then
setup; printf '%s\n' "331 proofs/s2.lean alice p-s2" "332 proofs/s3.lean bob rejectme-s3" | claim
git -C "$fx/seed" checkout -q -b envb; echo "s4 changed" > "$fx/seed/statements/s4.lean"; git -C "$fx/seed" commit -qam envb
git -C "$fx/seed" push -q "file://$fx/origin.git" envb; git -C "$fx/seed" checkout -q main
git -C "$fx/ws" fetch -q origin envb 2>/dev/null; git -C "$fx/seed" rev-parse envb > "$MOCK_LF/env"
SITE_REMOTE_ACCEPT=land run || fail "L: $(tail -5 "$fx/err")"
[[ $(reported 331) == "defer the checking server checked it against a commit that is not on main"* && $(reported 332) == "defer the checking server checked it against a commit that is not on main"* ]] || fail "L: $(reported 331) / $(reported 332)"

fi
# 34. (M) SITE_REMOTE_FAULT=local: a batch the server lost mid-claim (land) is checked here.
if want 34; then
setup; : > "$MOCK_LF/gone"; echo "341 proofs/s2.lean alice p-s2" | claim
SITE_REMOTE_FAULT=local SITE_REMOTE_ACCEPT=land run || fail "M: $(tail -5 "$fx/err")"
[[ $(reported 341) == landed* && $(local_checks) == 1 ]] || fail "M: $(reported 341), local $(local_checks)"

fi
# 35. (N) check: a statement the server rejects rejects its proof (already to be checked here), never checked here.
if want 35; then
setup; printf '%s\n' "351 statements/n35.lean alice rejectme-n35" "352/s351 proofs/n35.lean alice p-n35" | claim
run || fail "N: $(tail -5 "$fx/err")"
[[ $(reported 352) == "rejected its prerequisite statements/n35.lean in this claim was not merged" && $(local_checks) == 0 ]] || fail "N: $(reported 352), local $(local_checks)"

fi
# 36. (O) Room that opens one file at a time while a file is in flight: the rest go in one part, not one POST each.
if want 36; then
setup; echo 8 > "$MOCK_LF/delay"; printf '4\n1\n1\n1\n1\n4\n' > "$MOCK_LF/rooms"
printf '%s\n' "361 statements/o1.lean alice straggler-o1" "362 statements/o2.lean bob o2" "363 statements/o3.lean carol o3" "364 statements/o4.lean dan o4" | claim
SITE_REMOTE_ACCEPT=land run || fail "O: $(tail -5 "$fx/err")"
for s in 361 362 363 364; do [[ $(reported "$s") == landed* ]] || fail "O: $s $(reported "$s")"; done
[[ $(posts) == 2 && $(jq -s '.[1].files | length' "$MOCK_LF/posts.log") == 3 ]] || fail "O: $(jq -c '[.client_batch_id, (.files | length)]' "$MOCK_LF/posts.log")"

# --- round 3 of the reviews (RESPONSES.md "Round 3", findings 1-8): one case per behavioural fix --------------------

fi
# 37. (1) The wait for room ends with files never sent. check: they are checked here (never worse than without the
# server), not deferred. land with SITE_REMOTE_FAULT=local: the statement is checked here and its proof, which waited
# for it to land, follows it (the exit-time routing comes before r_settle). land, the server silent while files wait
# (a 429's Retry-After): the files never sent are the server's doing (r_infra: bounded by the week), not kept unbounded.
if want 37; then
setup; echo 0 > "$MOCK_LF/room"; echo 2 > "$MOCK_LF/rooms"
printf '%s\n' "371 proofs/s2.lean alice p-s2" "372 proofs/s3.lean bob p-s3" | claim
SITE_REMOTE_WAIT_MAX=3 SITE_REMOTE_ROOM_SECONDS=1 run || fail "1 check: $(tail -5 "$fx/err")"
[[ $(reported 371) == landed* && $(reported 372) == landed* && $(local_checks) == 2 && $(posts) == 0 ]] || fail "1 check: $(reported 371) / $(reported 372), local $(local_checks), posts $(posts)"
setup; echo 0 > "$MOCK_LF/room"; echo 2 > "$MOCK_LF/rooms"
printf '%s\n' "373/sQ statements/q1.lean alice q1" "374/sQ proofs/q1.lean alice p-q1" | claim
SITE_REMOTE_FAULT=local SITE_REMOTE_ACCEPT=land SITE_REMOTE_WAIT_MAX=3 SITE_REMOTE_ROOM_SECONDS=1 run || fail "1 local: $(tail -5 "$fx/err")"
[[ $(reported 373) == landed* && $(reported 374) == landed* && $(local_checks) == 2 ]] || fail "1 local: $(reported 373) / $(reported 374), local $(local_checks)"
setup; echo 60 > "$MOCK_LF/delay"; printf '3\n1\n5\n' > "$MOCK_LF/rooms"; echo 1 > "$MOCK_LF/fullskip"; echo 1 > "$MOCK_LF/full"
echo 120 > "$MOCK_LF/retryafter"; : > "$MOCK_LF/eventsdown"
printf '%s\n' "375 statements/u1.lean alice straggler-u1" "376 statements/u2.lean bob u2" "377 statements/u3.lean carol u3" | claim; old 377
SITE_REMOTE_ACCEPT=land SITE_REMOTE_MIN_PART=1 SITE_REMOTE_LOST_SECONDS=30 SITE_REMOTE_429_TRIES=10 run || fail "1 lost: $(tail -5 "$fx/err")"
[[ $(reported 375) == "defer the checking server stopped answering: tried again" &&
   $(reported 376) == "defer the checking server stopped answering before it was sent: tried again" &&
   $(reported 377) == "rejected the checking server stopped answering before it was sent: tried again (waited a week)" ]] ||
  fail "1 lost: $(reported 375) / $(reported 376) / $(reported 377)"

fi
# 38. (2) A Lean timeout that would count (a second try: rejected; a first: back with slow) is held to the rejection's
# env rules: an env_commit older than the file's base, or a prerequisite other than the one meant: checked again.
if want 38; then
setup; echo "381 proofs/s2.lean alice slowpoke-s2" | claim
echo s5 > "$fx/seed/statements/s5.lean"; git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm newer; git -C "$fx/seed" push -q "file://$fx/origin.git" main
echo "$main0" > "$MOCK_LF/env"
SITE_REMOTE_ACCEPT=land run || fail "2 env: $(tail -5 "$fx/err")"
[[ $(reported 381) == "defer the checking server checked it against an older main than this claim needs"* ]] || fail "2 env: $(reported 381)"
setup; echo "382 proofs/s2.lean alice slowpoke-s2" | claim
echo "s2 changed" > "$fx/seed/statements/s2.lean"; git -C "$fx/seed" commit -qam m1; git -C "$fx/seed" rev-parse HEAD > "$MOCK_LF/env"
echo "git -C '$fx/seed' push -q 'file://$fx/origin.git' main" > "$MOCK_LF/onpost"
SITE_REMOTE_ACCEPT=land run || fail "2 ctx: $(tail -5 "$fx/err")"
[[ $(reported 382) == "defer a prerequisite the checking server checked it against is not the one this claim meant: checked again" ]] || fail "2 ctx: $(reported 382)"
! jq -e 'select(.seq == 382 and .slow)' "$MOCK_SITE/reports.log" > /dev/null || fail "2 ctx: counted as slow"

fi
# 39. (3) A part never waits for more room than can ever be had: the server's limit (4) less this claim's file in
# flight (1) is 3, below SITE_REMOTE_MIN_PART (8): 3 files are sent while the straggler runs, not after it.
if want 39; then
setup; echo 4 > "$MOCK_LF/limit"; echo 8 > "$MOCK_LF/delay"; printf '4\n1\n3\n' > "$MOCK_LF/rooms"
printf '%s\n' "391 statements/v1.lean alice straggler-v1" "392 statements/v2.lean bob v2" "393 statements/v3.lean carol v3" \
  "394 statements/v4.lean dan v4" "395 statements/v5.lean erin v5" | claim
SITE_REMOTE_ACCEPT=land run || fail "3: $(tail -5 "$fx/err")"
for s in 391 392 393 394 395; do [[ $(reported "$s") == landed* ]] || fail "3: $s $(reported "$s")"; done
pt=$(jq -s '[.[] | select(.method == "POST" and (.path | startswith("/v1/batches?"))) | .t]' "$MOCK_LF/calls.log")
python3 -c "import json, sys; t = json.loads(sys.argv[1]); sys.exit(0 if len(t) >= 2 and t[1] - t[0] < 5 else 1)" "$pt" &&
  [[ $(jq -s '.[1].files | length' "$MOCK_LF/posts.log") == 3 ]] || fail "3: the second part waited for the straggler: $pt $(jq -c '[.client_batch_id, (.files | length)]' "$MOCK_LF/posts.log")"

fi
# 40. (4) Budgets: a pause for room never outlasts SITE_REMOTE_WAIT_MAX (SITE_REMOTE_ROOM_SECONDS 600); no part is sent
# once the wait is over (a slow POST took it: the rest are checked here, check mode).
if want 40; then
setup; echo 0 > "$MOCK_LF/room"; echo 2 > "$MOCK_LF/rooms"; echo "401 proofs/s2.lean alice p-s2" | claim
t0=$(date +%s); SITE_REMOTE_WAIT_MAX=3 SITE_REMOTE_ROOM_SECONDS=600 run || fail "4 nap: $(tail -5 "$fx/err")"
(( $(date +%s) - t0 < 60 )) && [[ $(reported 401) == landed* ]] || fail "4 nap: $(( $(date +%s) - t0 )) s, $(reported 401)"
setup; echo 3 > "$MOCK_LF/postdelay"; printf '3\n1\n1\n1\n' > "$MOCK_LF/rooms"
printf '%s\n' "402 statements/x1.lean alice x1" "403 statements/x2.lean bob x2" "404 statements/x3.lean carol x3" | claim
SITE_REMOTE_WAIT_MAX=2 SITE_REMOTE_MIN_PART=1 run || fail "4 parts: $(tail -5 "$fx/err")"
# (round 4: the POST itself is cut at the wait's end, 2 s, not given 5 s: its files count as not sent and are checked
# here; the only other POST is the recovery of that part's client_batch_id, r_recover, so its batch is cancelled)
[[ $(jq -r .client_batch_id "$MOCK_LF/posts.log" | sort -u | wc -l) == 1 && $(local_checks) == 3 && $(reported 402) == landed* && $(reported 403) == landed* && $(reported 404) == landed* ]] ||
  fail "4 parts: posts $(jq -c '[.client_batch_id, (.files | length)]' "$MOCK_LF/posts.log"), local $(local_checks), $(reported 403)"

fi
# 41. (5) The site's renewal and the server's leases never wait for each other: the site's renewal hangs (50 s) and
# every server renewal hangs (30 s, cut at 15 s), yet the open batch is renewed every lease_s / 3 (20 s) throughout,
# and the site's claim on time.
if want 41; then
setup; echo 75 > "$MOCK_LF/delay"; echo 30 > "$MOCK_LF/renewslow"; echo 50 > "$MOCK_SITE/renewslow"
echo "411 statements/y1.lean alice straggler-y1" | claim
SITE_RENEW_SECONDS=60 SITE_REMOTE_LEASE=60 SITE_REMOTE_WAIT_MAX=200 run || fail "5: $(tail -5 "$fx/err")"
t0=$(jq -s '[.[] | select(.action == "claim") | .t] | min' "$MOCK_SITE/requests.log")
t1=$(jq -s '[.[] | select(.action == "renew") | .t] | min // 1e12' "$MOCK_SITE/requests.log")
b=$(grep -oE 'files sent to the checking server at once \(batch b_[0-9]+' "$fx/err" | grep -oE 'b_[0-9]+$' | head -1)
rt=$(dtime "${b:-x}")
python3 -c "import json, sys; t0 = float(sys.argv[1]); t = json.loads(sys.argv[2]); sys.exit(0 if any(t0 + 50 <= x <= t0 + 72 for x in t) and any(t0 + 30 <= x < t0 + 50 for x in t) else 1)" "$t0" "$rt" ||
  fail "5: the batch's renewals (from the claim): $(python3 -c "import json, sys; print([round(x - float(sys.argv[1])) for x in json.loads(sys.argv[2])])" "$t0" "$rt")"
python3 -c "import sys; sys.exit(0 if $t1 - $t0 <= 72 else 1)" || fail "5: the site's claim first renewed $(python3 -c "print(int($t1 - $t0))") s after the claim"
[[ $(reported 411) == landed* ]] || fail "5: $(reported 411)"

fi
# 42. (7) Nothing checked for the runner's sake before anything was sent: exit 7, not 6 (the deadline too near to send
# anything; a file that could not be read to send it).
if want 42; then
setup; echo "421 proofs/s2.lean alice p-s2" | claim
SITE_DEADLINE=$(( $(date +%s) + 40 )) SITE_CHECK_MAX=1 SITE_REMOTE_TRY_TIMEOUT=60 SITE_REMOTE_TAIL=5 SITE_REMOTE_ACCEPT=land run; (( RC == 7 )) || fail "7 deadline: exit $RC (want 7)"
[[ $(reported 421) == "defer the run's deadline is too near to send it to the checking server: tried again" && $(posts) == 0 ]] || fail "7 deadline: $(reported 421), posts $(posts)"
setup; echo "422 proofs/s2.lean alice p-s2" | claim; mkdir -p "$fx/bc/rf/0.lean"
SITE_REMOTE_ACCEPT=land run; (( RC == 7 )) || fail "7 unreadable: exit $RC (want 7)"
[[ $(reported 422) == "defer the file could not be read to send it: tried again" ]] || fail "7 unreadable: $(reported 422)"

fi
# 43. (8) After a 413 isolates the file the server refuses, the rest go in one part again (not one POST each).
if want 43; then
setup; printf '%s\n' "431 statements/z1.lean alice toobig-z1" "432 statements/z2.lean bob z2" "433 statements/z3.lean carol z3" "434 statements/z4.lean dan z4" | claim
SITE_REMOTE_ACCEPT=land run || fail "8 cap: $(tail -5 "$fx/err")"
[[ $(reported 431) == "defer the checking server refused to check it (HTTP 413): tried again" && $(reported 432) == landed* && $(reported 434) == landed* && $(posts) == 4 ]] ||
  fail "8 cap: $(reported 431) / $(reported 432), posts $(jq -c '[.client_batch_id, (.files | length)]' "$MOCK_LF/posts.log")"

fi
# 44. (8) A rejection whose own path changed on main between the commit it was sent on and env_commit (lts-check's
# shortest-proof rule weighs it against main's file: a landing, or a reverted one): checked again, never rejected.
if want 44; then
setup; echo "441 proofs/s2.lean alice rejectme-s2" | claim
echo "theorem s2 : True := trivial" > "$fx/seed/proofs/s2.lean"; git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm p2; git -C "$fx/seed" rev-parse HEAD > "$MOCK_LF/env"
echo "git -C '$fx/seed' push -q 'file://$fx/origin.git' main" > "$MOCK_LF/onpost"
SITE_REMOTE_ACCEPT=land run || fail "8 own path: $(tail -5 "$fx/err")"
[[ $(reported 441) == "defer its own path on the main the checking server checked it against is not the one this claim meant: checked again" ]] || fail "8 own path: $(reported 441)"

fi
# 45. (4, last: the mock's POST thread sleeps on) Every request is cut at the time left: a POST that hangs (30 s) is cut
# at SITE_REMOTE_WAIT_MAX and not tried again past it. Round 4: the cut is the wait's end, not the server's failure, so
# the file counts as never sent (check: checked here, as any file the wait left unsent); the part's client_batch_id is
# POSTed once more at the end (r_recover, its own 15 s budget: here it hangs too) and, round 5, again at the exit (30 s
# of its own), then logged as unresolved.
if want 45; then
setup; echo 30 > "$MOCK_LF/postdelay"; echo "451 proofs/s2.lean alice p-s2" | claim
t0=$(date +%s); SITE_REMOTE_WAIT_MAX=4 run || fail "4 cut: exit $RC"
(( $(date +%s) - t0 < 65 )) && [[ $(reported 451) == landed* && $(local_checks) == 1 ]] || fail "4 cut: $(( $(date +%s) - t0 )) s, $(reported 451), local $(local_checks)"
grep -q "whether the checking server made a batch for .* is not known" "$fx/err" || fail "4 cut: no recovery: $(tail -3 "$fx/err")"

# --- round 4 of the reviews (RESPONSES.md "Round 4", findings 1-7): one case per behavioural fix ---------------------

fi
# 46. (1) land: an accept lands only with env_pinned (lts-check compiled against an immutable snapshot of env_commit):
# without it the file is checked here (the official check) and lands from there; with it and parity, it lands as is.
if want 46; then
setup; : > "$MOCK_LF/unpinned"; printf '%s\n' "461 proofs/s2.lean alice p-s2" "462 statements/w46.lean bob w46" | claim
SITE_REMOTE_ACCEPT=land run || fail "1 unpinned: $(tail -5 "$fx/err")"
[[ $(reported 461) == landed* && $(reported 462) == landed* && $(local_checks) == 2 ]] || fail "1 unpinned: $(reported 461) / $(reported 462), local $(local_checks)"
grep -q "does not say its environment was pinned (env_pinned): checked here" "$fx/err" || fail "1 unpinned: not logged"
setup; printf '%s\n' "463 proofs/s2.lean alice p-s2" "464 statements/w47.lean bob w47" | claim
SITE_REMOTE_ACCEPT=land run || fail "1 pinned: $(tail -5 "$fx/err")"
[[ $(reported 463) == landed* && $(reported 464) == landed* && $(local_checks) == 0 ]] || fail "1 pinned: $(reported 463) / $(reported 464), local $(local_checks)"
# (a rejection needs no pin, as check mode has always taken it)
setup; : > "$MOCK_LF/unpinned"; echo "465 proofs/s2.lean alice rejectme-s2" | claim
SITE_REMOTE_ACCEPT=land run || fail "1 rejection: $(tail -5 "$fx/err")"
[[ $(reported 465) == "rejected Lean error"* && $(local_checks) == 0 ]] || fail "1 rejection: $(reported 465), local $(local_checks)"

fi
# 47. (2) The wait's budget: no events long-poll asks for a wait past SITE_REMOTE_WAIT_MAX, and no call is made to the
# server after it but the cancels (and r_recover's POST); a long-poll the budget cut short is not the server's
# silence (an events request that takes 40 s, SITE_REMOTE_LOST_SECONDS 30: the wait ends as "no verdict within", not
# as "stopped answering").
if want 47; then
setup; echo 60 > "$MOCK_LF/delay"; echo "471 statements/w471.lean alice straggler-w471" | claim
SITE_REMOTE_ACCEPT=land SITE_REMOTE_WAIT_MAX=7 run || fail "2 budget: $(tail -5 "$fx/err")"
tp=$(jq -s '[.[] | select(.method == "POST" and (.path | startswith("/v1/batches?"))) | .t] | min' "$MOCK_LF/calls.log")
bad=$(jq -sc --argjson tp "$tp" '[.[] | select(.method == "GET" and (.path | test("/events\\?"))) | {t, w: (.path | capture("wait=(?<w>[0-9]+)").w | tonumber)} | select(.t + .w > $tp + 7 + 1)]' "$MOCK_LF/calls.log")
[[ $bad == "[]" ]] || fail "2 budget: long-polls past the wait: $bad (POST at $tp)"
late=$(jq -sc --argjson tp "$tp" '[.[] | select(.method == "GET" and .t > $tp + 7 + 1) | .path]' "$MOCK_LF/calls.log")
[[ $late == "[]" ]] || fail "2 budget: calls after the wait: $late"
[[ $(reported 471) == "defer no verdict from the checking server within 7s: tried again" ]] || fail "2 budget: $(reported 471)"
setup; echo 40 > "$MOCK_LF/eventshang"; echo "472 statements/w472.lean alice w472" | claim
SITE_REMOTE_ACCEPT=land SITE_REMOTE_WAIT_MAX=35 SITE_REMOTE_LOST_SECONDS=30 run || fail "2 silent: $(tail -5 "$fx/err")"
[[ $(reported 472) == "defer no verdict from the checking server within 35s: tried again" ]] && ! grep -q "has not answered" "$fx/err" ||
  fail "2 silent: $(reported 472) $(grep "has not answered" "$fx/err")"

fi
# 48. (3) The server is sent the receipt's exact bytes: a CR-only file and a CRLF file arrive with their receipt's blob
# (not with LF line ends) and land with it.
if want 48; then
setup; printf '%s\n' "481 statements/cr48.lean alice x" "482 statements/crlf48.lean bob y" | claim
setc 481 'theorem cr : True := by\rtrivial\r'; setc 482 'theorem crlf : True := by\r\n  trivial\r\n'
b1=$(printf 'theorem cr : True := by\rtrivial\r' | git hash-object --stdin); b2=$(printf 'theorem crlf : True := by\r\n  trivial\r\n' | git hash-object --stdin)
SITE_REMOTE_ACCEPT=land run || fail "3 bytes: $(tail -5 "$fx/err")"
[[ $(jq -r '.files[] | select(.id == "s481") | .blob' "$MOCK_LF/posts.log") == "$b1" && $(jq -r '.files[] | select(.id == "s482") | .blob' "$MOCK_LF/posts.log") == "$b2" ]] ||
  fail "3 bytes: sent $(jq -c '[.files[] | {id, blob}]' "$MOCK_LF/posts.log"), want $b1 $b2"
[[ $(reported 481) == landed* && $(reported 482) == landed* && $(local_checks) == 0 ]] || fail "3 bytes: $(reported 481) / $(reported 482), local $(local_checks)"
[[ $(git --git-dir="$fx/origin.git" rev-parse main:statements/cr48.lean) == "$b1" && $(git --git-dir="$fx/origin.git" rev-parse main:statements/crlf48.lean) == "$b2" ]] || fail "3 bytes: landed blobs"

fi
# 49. (4) A POST whose answer comes after the wait's end (the server made the batch): the files count as not sent
# (check: checked here); its client_batch_id was recorded before it was sent, is POSTed again at the end (the server
# answers with the batch it made, duplicate) and that batch is cancelled.
if want 49; then
setup; : > "$MOCK_LF/postlate"; echo 1 > "$MOCK_LF/postlate"; echo 10 > "$MOCK_LF/postlatesecs"; echo "491 proofs/s2.lean alice p-s2" | claim
SITE_REMOTE_WAIT_MAX=3 run || fail "4 late: $(tail -5 "$fx/err")"
[[ $(posts) == 2 && $(jq -r .client_batch_id "$MOCK_LF/posts.log" | sort -u | wc -l) == 1 ]] || fail "4 late: posts $(jq -c '[.client_batch_id, (.files | length)]' "$MOCK_LF/posts.log")"
b=$(grep -oE 'batch b_[0-9]+ on the checking server \(client_batch_id [^,]*, its POST.s answer lost\)' "$fx/err" | grep -oE 'b_[0-9]+' | head -1)
[[ -n $b ]] && jq -e --arg b "$b" 'select(.method == "DELETE" and (.path | test("^/v1/batches/" + $b + "([?]|$)")))' "$MOCK_LF/calls.log" > /dev/null ||
  fail "4 late: its batch (${b:-none}) not cancelled: $(jq -c 'select(.method == "DELETE") | .path' "$MOCK_LF/calls.log")"
[[ $(reported 491) == landed* && $(local_checks) == 1 ]] || fail "4 late: $(reported 491), local $(local_checks)"

fi
# 50. (5) check, the run's deadline while a statement waits for room (three batches in flight whose long-polls hang,
# 25 s each, take the run past it in one pass): the statement goes back, and its proof (to be checked here) goes back
# with it in remote_checks, before r_settle: nothing is left undecided for the checks here.
if want 50; then
setup; echo 100 > "$MOCK_LF/eventshang"; printf '9\n1\n1\n1\n0\n0\n0\n0\n0\n0\n0\n0\n0\n0\n' > "$MOCK_LF/rooms"
printf '%s\n' "501 statements/x501.lean carol x501" "502 statements/x502.lean dan x502" "505 statements/x505.lean erin x505" "503/sZ statements/z50.lean alice z50" "504/sZ proofs/z50.lean alice p-z50" | claim
SITE_DEADLINE=$(( $(date +%s) + 80 )) SITE_CHECK_MAX=1 SITE_REMOTE_TRY_TIMEOUT=60 SITE_REMOTE_TAIL=5 SITE_REMOTE_LOST_SECONDS=600 SITE_REMOTE_ROOM_SECONDS=1 SITE_REMOTE_MIN_PART=1 run
# (round 5: the hanging long-polls are cut at the deadline less the tail, not at the deadline, so the loop sees the
# statement once more before the tail and sends it back as too near to send; either way it goes back, no try used)
[[ $(reported 503) == "defer the run's deadline "*" to the checking server: tried again" && $(reported 504) == "defer its statements/z50.lean waits" ]] || fail "5: $(reported 503) / $(reported 504)"
grep -q "checking server: [0-9]* rounds; 0 files left to check here" "$fx/err" && (( $(local_checks) == 0 )) || fail "5: $(grep 'files left to check here' "$fx/err"), local $(local_checks)"

fi
# 51. (6) The cancels at the exit come after the renewal loops stop and have a budget of their own (10 s a try), not
# the wait's spent one: a DELETE that takes 7 s, in a run killed mid-wait, succeeds; no renewal after it.
if want 51; then
setup; echo 60 > "$MOCK_LF/delay"; echo 7 > "$MOCK_LF/deleteslow"; echo "511 statements/w511.lean alice straggler-w511" | claim
( WS="$fx/ws" BC="$fx/bc" LANES=2 SITE_REMOTE_ACCEPT=land SITE_REMOTE_WAIT_MAX=6 SITE_REMOTE_LEASE=60 exec bash "$fx/repo/tools/site_batch.sh" > "$fx/out" 2> "$fx/err" ) & kp=$!
until_polled 20; kill -TERM "$kp"; wait "$kp" 2>/dev/null
! grep -q "could not cancel batch" "$fx/err" && ! grep -q "batches still open" "$fx/err" || fail "6: $(grep -E 'cancel|still open' "$fx/err")"
td=$(jq -s '[.[] | select(.method == "DELETE") | .t] | min // 0' "$MOCK_LF/calls.log")
[[ $td != 0 ]] && [[ $(jq -s --argjson td "$td" '[.[] | select(.method == "POST" and (.path | test("/renew")) and .t > $td)] | length' "$MOCK_LF/calls.log") == 0 ]] || fail "6: no DELETE, or a renewal after it"

fi
# 52. (7) Nits. check: an accept against an older main is checked here (the env rules are for verdicts that count), not
# deferred. A rejection of a file sent after a wave (on the landing tip) whose own path changed on main after START
# (another lane landed it): weighed against START, so checked again, never rejected.
if want 52; then
setup; echo "521 proofs/s2.lean alice p-s2" | claim
echo s5 > "$fx/seed/statements/s5.lean"; git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm newer; git -C "$fx/seed" push -q "file://$fx/origin.git" main
echo "$main0" > "$MOCK_LF/env"
run || fail "7 check env: $(tail -5 "$fx/err")"
[[ $(reported 521) == landed* && $(local_checks) == 1 ]] || fail "7 check env: $(reported 521), local $(local_checks)"
setup; printf '9\n1\n' > "$MOCK_LF/rooms"; echo 1 > "$MOCK_LF/fullskip"; echo 1 > "$MOCK_LF/full"; echo 5 > "$MOCK_LF/retryafter"
printf '%s\n' "522 statements/w522.lean alice w522" "523 proofs/s2.lean bob rejectme-s2" | claim
echo "theorem s2 : True := trivial" > "$fx/seed/proofs/s2.lean"; git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm other-lane
echo "git -C '$fx/seed' push -q 'file://$fx/origin.git' main" > "$MOCK_LF/onpost"
SITE_REMOTE_ACCEPT=land SITE_REMOTE_MIN_PART=1 run || fail "7 own path: $(tail -5 "$fx/err")"
[[ $(reported 522) == landed* && $(jq -s '.[-1].oma_commit' "$MOCK_LF/posts.log") != "\"$main0\"" ]] || fail "7 own path: $(reported 522), sent on $(jq -s -c '[.[].oma_commit]' "$MOCK_LF/posts.log")"
[[ $(reported 523) == "defer its own path on the main the checking server checked it against is not the one this claim meant: checked again" ]] || fail "7 own path: $(reported 523)"

# --- round 5 of the reviews (RESPONSES.md "Round 5"): one case per behavioural fix -------------------------------------

fi
# 53. (Major 1) A POST whose answer was lost, and whose recovery POSTs get 5xx at the end of the checks: its
# client_batch_id stays pending and is POSTed again at the exit (a fixed budget), where its batch is found and
# cancelled. When the exit's tries fail too, it is logged there as unresolved, and the tries are bounded.
if want 53; then
setup; echo 1 > "$MOCK_LF/postlate"; echo 10 > "$MOCK_LF/postlatesecs"; echo 3 > "$MOCK_LF/dup503"; echo "531 proofs/s2.lean alice p-s2" | claim
SITE_REMOTE_WAIT_MAX=3 run || fail "M1 5xx: $(tail -5 "$fx/err")"
[[ $(posts) == 5 && $(jq -r .client_batch_id "$MOCK_LF/posts.log" | sort -u | wc -l) == 1 ]] && deleted "$(recovered)" ||
  fail "M1 5xx: posts $(cbids), DELETEs $(jq -c 'select(.method == "DELETE") | .path' "$MOCK_LF/calls.log")"
! grep -q "is not known" "$fx/err" && [[ $(reported 531) == landed* ]] || fail "M1 5xx: $(grep "is not known" "$fx/err"), $(reported 531)"
setup; echo 1 > "$MOCK_LF/postlate"; echo 10 > "$MOCK_LF/postlatesecs"; echo 99 > "$MOCK_LF/dup503"; echo "532 proofs/s2.lean alice p-s2" | claim
SITE_REMOTE_WAIT_MAX=3 run || fail "M1 unresolved: $(tail -5 "$fx/err")"
cb=$(jq -r .client_batch_id "$MOCK_LF/posts.log" | head -1)
grep -q "error: whether the checking server made a batch for $cb is not known" "$fx/err" && (( $(posts) <= 7 )) && [[ $(dels) == 0 ]] ||
  fail "M1 unresolved: posts $(cbids), $(grep -c "is not known" "$fx/err") logged"

fi
# 54. (Major 1) An answer that says nothing usable is not the end of a pending POST: a 202 without a batch id, and a
# 401 (twice: tools/leanfast.py signs again once) after a try whose answer was lost (the first try made the batch, a proxy answered 503): the files are the
# server's doing, and the batch made is found (r_recover) and cancelled.
if want 54; then
setup; echo 1 > "$MOCK_LF/noid"; echo "541 statements/w541.lean alice w541" | claim
SITE_REMOTE_ACCEPT=land run
[[ $(reported 541) == "defer the checking server's answer had no batch: tried again" ]] && deleted "$(recovered)" ||
  fail "M1 no id: $(reported 541), DELETEs $(jq -c 'select(.method == "DELETE") | .path' "$MOCK_LF/calls.log")"
setup; echo 1 > "$MOCK_LF/made503"; echo "542 statements/w542.lean alice w542" | claim
echo "echo 2 > '$MOCK_LF/auth401'" > "$MOCK_LF/onpost"
SITE_REMOTE_ACCEPT=land run
[[ $(reported 542) == "defer the checking server did not take the files (HTTP 401"* ]] && deleted "$(recovered)" ||
  fail "M1 401: $(reported 542), posts $(cbids), DELETEs $(jq -c 'select(.method == "DELETE") | .path' "$MOCK_LF/calls.log")"

fi
# 55. (Major 2) The admission is checked again right before the POST: 72 s left, a try of 60 s and a tail of 5 s, a
# capacity call that takes 20 s: nothing is sent, the file goes back keeping its place, exit 7.
if want 55; then
setup; printf '0\n20\n' > "$MOCK_LF/capdelays"; echo "551 statements/w551.lean alice w551" | claim
SITE_DEADLINE=$(( $(date +%s) + 72 )) SITE_CHECK_MAX=1 SITE_REMOTE_TRY_TIMEOUT=60 SITE_REMOTE_TAIL=5 SITE_REMOTE_ACCEPT=land run; (( RC == 7 )) || fail "M2 admission: exit $RC (want 7)"
[[ $(posts) == 0 && $(reported 551) == "defer the run's deadline is too near to send it to the checking server: tried again" ]] || fail "M2 admission: posts $(posts), $(reported 551)"

fi
# 56. (Major 2) No request runs into the deadline's tail: events requests that hang are cut at the deadline less
# SITE_REMOTE_TAIL (here 15 s), not at the deadline, so the wait ends (the cancel) before the tail.
if want 56; then
setup; echo 100 > "$MOCK_LF/eventshang"; echo "561 statements/w561.lean alice w561" | claim
dl=$(( $(date +%s) + 80 ))
SITE_DEADLINE=$dl SITE_CHECK_MAX=1 SITE_REMOTE_TRY_TIMEOUT=60 SITE_REMOTE_TAIL=15 SITE_REMOTE_ACCEPT=land run
td=$(jq -s '[.[] | select(.method == "DELETE") | .t] | min // 0 | floor' "$MOCK_LF/calls.log")
(( td > 0 && td <= dl - 15 + 3 )) && [[ $(reported 561) == "defer no verdict from the checking server in this run: tried again" ]] ||
  fail "M2 tail: the cancel at $(( td - dl ))s from the deadline (want <= -12), $(reported 561)"

fi
# 57. (nit) A $BC/remote.pending left by an earlier run is removed at the start with the other files: its
# client_batch_id is never POSTed by this run.
if want 57; then
setup; echo "571 proofs/s2.lean alice p-s2" | claim
mkdir -p "$fx/bc/rf"; echo x > "$fx/bc/rf/old.lean"
printf 's1\tstatements/old57.lean\t1000\t%s\n' "$fx/bc/rf/old.lean" > "$fx/bc/rf/manifest.old"
printf 'cold-r1-p1\t%s\t%s\n' "$main0" "$fx/bc/rf/manifest.old" > "$fx/bc/remote.pending"
run || fail "stale pending: $(tail -5 "$fx/err")"
! grep -q '"cold-r1-p1"' "$MOCK_LF/posts.log" && [[ $(reported 571) == landed* ]] || fail "stale pending: posts $(cbids), $(reported 571)"

fi
# 58. (nit) The wait's last seconds are still polled (a poll that waits less, down to 0), not slept through: with a
# straggler that never comes in time (SITE_REMOTE_WAIT_MAX 14), events requests go on until 2 s before the wait's end
# (round 4: none in its last 4 s).
if want 58; then
setup; echo 60 > "$MOCK_LF/delay"; echo "581 statements/w581.lean alice straggler-w581" | claim
SITE_REMOTE_ACCEPT=land SITE_REMOTE_WAIT_MAX=14 run
# (to the tenth of a second, from the mock's own clock: the wait's end is the cancel of the batch the wait leaves (its
# DELETE: the end of the wait, measured 14.0 +- 0.1 s after the POST), the last events request's end its time plus its
# wait (at most 2 s; the last one waits 0). Whole seconds from the log made a 1 s margin of rounding. No POST, no DELETE
# or no events request: -999, a FAIL)
dz=$(jq -s '([.[] | select(.method == "POST" and (.path | test("^/v1/batches([?]|$)")))] | length) as $np
  | ([.[] | select(.method == "DELETE") | .t] | min) as $end
  | ([.[] | select(.method == "GET" and (.path | test("/events\\?"))) | .t + ([(.path | capture("[?&]wait=(?<w>[0-9]+)").w | tonumber), 2] | min)] | max) as $last
  | if $np == 0 or $end == null or $last == null then -999 else ($last - $end) * 10 | floor end' "$MOCK_LF/calls.log")
[[ $dz =~ ^-?[0-9]+$ ]] && (( dz >= -30 )) && [[ $(reported 581) == "defer no verdict from the checking server within 14s: tried again" ]] ||
  fail "dead zone: the last events request ended ${dz:-?} tenths of a second from the wait's end (want >= -30), $(reported 581)"

fi
# 59. (nit) After an events error near the wait's end the poll pauses for what is left of the wait, never spins (round
# 4 spun for the second in which 5 s were left: timing-dependent, so this case guards the bound).
if want 59; then
setup; : > "$MOCK_LF/eventsdown"; echo "591 statements/w591.lean alice straggler-w591" | claim
SITE_REMOTE_ACCEPT=land SITE_REMOTE_WAIT_MAX=12 run
ne=$(jq -s '[.[] | select(.method == "GET" and (.path | test("/events\\?")))] | length' "$MOCK_LF/calls.log")
(( ne >= 1 && ne <= 5 )) || fail "error spin: $ne events requests in a 12 s wait"

fi
# 60. (nit) A pause while nothing is in flight (no room) never runs past the end of the wait (r_until).
if want 60; then
setup; printf '9\n0\n' > "$MOCK_LF/rooms"; echo "601 statements/w601.lean alice w601" | claim
rm -f "$fx/sleeps"; PATH="$fx/sb:$PATH" SITE_REMOTE_ACCEPT=land SITE_REMOTE_WAIT_MAX=6 SITE_REMOTE_ROOM_SECONDS=600 run
ts=$(grep -m1 "checking server: accepted files" "$fx/err" | cut -d' ' -f1); t0=$(date -u -d "$(date -u +%F) $ts" +%s)
# (the wait ends at t0 + 6 in whole seconds, and the tool sizes each pause from a whole-second now; the stub logs the
# pause's start to the nanosecond, so a second that turns over between the two adds up to 1 s: 2 s allowed, not 1)
late=$(awk -v u=$(( t0 + 6 + 2 )) '$2 ~ /^[0-9]+$/ && $2 >= 1 && $2 <= 100 && $1 + $2 >= u' "$fx/sleeps" 2>/dev/null)
[[ -s $fx/sleeps && -z $late ]] && [[ $(reported 601) == "defer the checking server had no room for it within 6s: tried again" ]] ||
  fail "nap: sleeps past the wait's end: $late (start $t0), $(reported 601)"

fi
# 61. (nit) land: a POST cut at the wait's end is reported as such, not as "no room" (its batch is found and cancelled).
if want 61; then
setup; echo 1 > "$MOCK_LF/postlate"; echo 10 > "$MOCK_LF/postlatesecs"; echo "611 statements/w611.lean alice w611" | claim
SITE_REMOTE_ACCEPT=land SITE_REMOTE_WAIT_MAX=3 run
[[ $(reported 611) == "defer the checking server did not answer the POST that sent it within the 3s wait: tried again" ]] && deleted "$(recovered)" ||
  fail "cut wording: $(reported 611)"

# --- round 6 of the reviews (RESPONSES.md "Round 6") ------------------------------------------------------------------
fi
# 62. (Major) lts-api answers 413 also for a body it could not read whole (read_body, before the signature and the
# client_batch_id lookup), so a 413 after a try that may have made the batch is not the end of its pending entry:
# (a) the first try makes the batch, its answer is lost (503), the retry gets 413: the files are the server's doing
# (not split, not "refused"), the batch is found and cancelled; (b) a POST cut at the wait's end, the 3 recovery POSTs
# at the end of the checks get 413: the entry stays, the exit's recovery finds the batch and cancels it; (c) a 413 to
# the first try of an id still splits the part.
if want 62; then
setup; echo 1 > "$MOCK_LF/made503"; echo "621 statements/w621.lean alice w621" | claim
echo "echo 1 > '$MOCK_LF/body413'" > "$MOCK_LF/onpost"
SITE_REMOTE_ACCEPT=land run
[[ $(reported 621) == "defer the checking server did not take the files (HTTP 413"* ]] && deleted "$(recovered)" ||
  fail "413 retry: $(reported 621), posts $(cbids), DELETEs $(jq -c 'select(.method == "DELETE") | .path' "$MOCK_LF/calls.log")"
setup; echo 1 > "$MOCK_LF/postlate"; echo 10 > "$MOCK_LF/postlatesecs"; echo "622 proofs/s2.lean alice p-s2" | claim
echo "echo 3 > '$MOCK_LF/body413'" > "$MOCK_LF/onpost"
SITE_REMOTE_WAIT_MAX=3 run || fail "413 recovery: $(tail -5 "$fx/err")"
(( $(grep -c "did not say whether it made a batch for .* (HTTP 413)" "$fx/err") == 3 )) && deleted "$(recovered)" && ! grep -q "is not known" "$fx/err" ||
  fail "413 recovery: $(grep -c "HTTP 413" "$fx/err") 413s logged, posts $(cbids), DELETEs $(jq -c 'select(.method == "DELETE") | .path' "$MOCK_LF/calls.log")"
setup; echo 1 > "$MOCK_LF/body413"; printf '%s\n' "623 statements/w623.lean alice w623" "624 statements/w624.lean bob w624" | claim
SITE_REMOTE_ACCEPT=land run || fail "413 split: $(tail -5 "$fx/err")"
grep -q "refused round 1 part 1 of 2 files (HTTP 413" "$fx/err" && [[ $(jq -s -c '[.[].files | length]' "$MOCK_LF/posts.log") == "[1,1]" ]] &&
  [[ $(reported 623) == landed* && $(reported 624) == landed* ]] || fail "413 split: $(jq -s -c '[.[].files | length]' "$MOCK_LF/posts.log"), $(reported 623), $(reported 624)"

fi
# 63. (nits) The wait's end: one last poll of a batch that does not wait (events?wait=0), not a loop of them; a nap
# never once the budget is spent.
if want 63; then
setup; echo 60 > "$MOCK_LF/delay"; echo "631 statements/w631.lean alice straggler-w631" | claim
SITE_REMOTE_ACCEPT=land SITE_REMOTE_WAIT_MAX=14 run
nz=$(jq -s '[.[] | select(.method == "GET" and (.path | test("/events\\?.*wait=0($|&)")))] | length' "$MOCK_LF/calls.log")
(( nz <= 1 )) && [[ $(reported 631) == "defer no verdict from the checking server within 14s: tried again" ]] ||
  fail "last poll: $nz events requests with wait=0, $(reported 631)"

# --- the follow-up after round 7 (RESPONSES.md "Follow-up after round 7") ---------------------------------------------
fi
# 64. (minor) A 429 ends a client_batch_id's ambiguity (RAMB) with its pending entry: a try lost (503, no batch made),
# the retry refused with 429, the same part sent again after the Retry-After gets 413: the body's (as for a first try),
# so the part is split [1,1] and both land; no pending entry is left (round 7: the stale RAMB made it "did not take the
# files (HTTP 413", deferred).
if want 64; then
setup; echo 1 > "$MOCK_LF/lost503"; printf '%s\n' "641 statements/w641.lean alice w641" "642 statements/w642.lean bob w642" | claim
echo "echo 1 > '$MOCK_LF/full'; echo \"echo 1 > '$MOCK_LF/body413'\" > '$MOCK_LF/onpost'" > "$MOCK_LF/onpost"
SITE_REMOTE_ACCEPT=land run || fail "429 then 413: $(tail -5 "$fx/err")"
grep -q "refused round 1 part 1 of 2 files (HTTP 413" "$fx/err" && [[ $(jq -s -c '[.[].files | length]' "$MOCK_LF/posts.log") == "[2,2,1,1]" ]] &&
  [[ $(reported 641) == landed* && $(reported 642) == landed* && ! -s $fx/bc/remote.pending ]] ||
  fail "429 then 413: posts $(jq -s -c '[.[].files | length]' "$MOCK_LF/posts.log"), $(reported 641), $(reported 642), pending $(cat "$fx/bc/remote.pending" 2>/dev/null)"

fi
# 65. (minor) A 429's Retry-After longer than SITE_REMOTE_ROOM_SECONDS is one pause of its own length, not a pause of
# SITE_REMOTE_ROOM_SECONDS (round 7: capped at it, so a pause of 2 s again and again); still never past the wait's end.
if want 65; then
setup; echo 1 > "$MOCK_LF/full"; echo 12 > "$MOCK_LF/retryafter"; echo "651 statements/w651.lean alice w651" | claim
rm -f "$fx/sleeps"; PATH="$fx/sb:$PATH" SITE_REMOTE_ACCEPT=land SITE_REMOTE_ROOM_SECONDS=2 run || fail "Retry-After: $(tail -5 "$fx/err")"
long=$(awk '$2 ~ /^[0-9]+$/ && $2 >= 10 && $2 <= 12' "$fx/sleeps" 2>/dev/null | wc -l); short=$(awk '$2 == 2' "$fx/sleeps" 2>/dev/null | wc -l)
(( long == 1 && short == 0 )) && [[ $(reported 651) == landed* ]] || fail "Retry-After: $long pauses of 10-12 s, $short of 2 s, $(reported 651)"
setup; echo 1 > "$MOCK_LF/full"; echo 60 > "$MOCK_LF/retryafter"; echo "652 statements/w652.lean alice w652" | claim
rm -f "$fx/sleeps"; PATH="$fx/sb:$PATH" SITE_REMOTE_ACCEPT=land SITE_REMOTE_WAIT_MAX=6 SITE_REMOTE_ROOM_SECONDS=2 run
ts=$(grep -m1 "checking server: accepted files" "$fx/err" | cut -d' ' -f1); t0=$(date -u -d "$(date -u +%F) $ts" +%s)
# (the wait ends at t0 + 6 in whole seconds, and the tool sizes each pause from a whole-second now; the stub logs the
# pause's start to the nanosecond, so a second that turns over between the two adds up to 1 s: 2 s allowed, not 1)
late=$(awk -v u=$(( t0 + 6 + 2 )) '$2 ~ /^[0-9]+$/ && $2 >= 1 && $2 <= 100 && $1 + $2 >= u' "$fx/sleeps" 2>/dev/null)
[[ -s $fx/sleeps && -z $late ]] && [[ $(reported 652) == defer* ]] || fail "Retry-After past the wait: $late (start $t0), $(reported 652)"

fi
# 66. (nit) The deadline less the tail: no request can reach into the tail (now + budget <= deadline - r_tail, round 8),
# and the loops' bound (time_left r_tail+1) holds exactly when the budget is at least 1 s, at every second around it;
# SITE_REMOTE_WAIT_MAX's end (r_until) as before.
if want 66; then
out=$(bash -c '
  set -u; eval "$(grep -E "^time_left\(\)" "$1/tools/site_batch.sh")"; source "$1/tools/site_batch_remote.sh"
  date() { echo "$NOW"; }
  deadline=1000000; r_tail=600; r_until=0
  for (( NOW = deadline - r_tail - 3; NOW <= deadline - r_tail + 3; NOW++ )); do
    b=$(r_budget 86400); (( b < 1 || NOW + b <= deadline - r_tail )) || echo "now $NOW: budget $b reaches into the tail"
    if time_left "$(( r_tail + 1 ))"; then (( b >= 1 )) || echo "now $NOW: time left, budget $b"; else (( b < 1 )) || echo "now $NOW: no time left, budget $b"; fi
  done
  r_until=999000; NOW=998999; [[ $(r_budget 86400) == 1 ]] || echo "r_until: $(r_budget 86400)"
  NOW=999000; [[ $(r_budget 86400) == 0 ]] || echo "r_until end: $(r_budget 86400)"' _ "$here" 2>&1)
[[ -z $out ]] || fail "budget at the tail: $out"

# --- rebased on site-second-try 68e6418: runner failures (runnerFault, sub_slow.f) and slowPassed -------------------
fi
# 67. A check on the server that ran Lean and ended with no verdict (a fault, a timeout outside Lean) is a runner
# failure: back with runnerFault, no try used, while the file has had fewer than SITE_RUNNER_FAULTS (3); a file that
# has had 3 is checked here (no runnerFault), never sent (round 10), where it lands. What never ran a check of the file
# (a lost batch) is not counted: r_infra, no runnerFault. A site that sends no runnerFaults: the claim is checked here,
# as one without slow.
if want 67; then
setup; echo "671 statements/f1.lean alice flaky" | claim; runf 671 2
SITE_REMOTE_ACCEPT=land run || fail "runner 2: $(tail -5 "$fx/err")"
[[ $(reported 671) == "defer the checking server could not check it (leanfast: server crash): tried again" && $(flags 671) == runnerFault && $(local_checks) == 0 ]] ||
  fail "runner 2: $(reported 671) [$(flags 671)], local $(local_checks)"
grep -q "a runner failure (3 of 3)" "$fx/err" || fail "runner 2: log"
setup; printf '%s
' "672 statements/f1.lean alice flaky" "673 statements/t9.lean bob slowbuild" "674 proofs/s2.lean carol noverdict-s2" | claim
runf 672 3; runf 673 3; runf 674 3
SITE_REMOTE_ACCEPT=land run || fail "runner 3: $(tail -5 "$fx/err")"
for q in 672 673 674; do [[ $(reported $q) == landed* ]] || fail "runner 3: $q $(reported $q) [$(flags $q)]"; done
(( $(local_checks) == 3 && $(posts) == 0 )) && grep -q "3 runner failures already: checked here, not sent" "$fx/err" || fail "runner 3: local $(local_checks), posts $(posts)"
setup; : > "$MOCK_LF/gone"; echo "675 proofs/s2.lean alice p-s2" | claim; runf 675 2
SITE_REMOTE_ACCEPT=land run || fail "runner, lost batch: $(tail -5 "$fx/err")"
[[ $(reported 675) == "defer the checking server lost its batch: tried again" && -z $(flags 675) ]] || fail "runner, lost batch: $(reported 675) [$(flags 675)]"
setup; echo "676 statements/f1.lean alice flaky" | claim; runf 676 0
SITE_REMOTE_FAULT=local SITE_REMOTE_ACCEPT=land run || fail "runner, local: $(tail -5 "$fx/err")"
[[ $(reported 676) == landed* && $(local_checks) == 1 ]] || fail "runner, local: $(reported 676), local $(local_checks)"
setup; echo "677 statements/n7.lean alice n7" | claim
jq 'map(del(.runnerFaults))' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
SITE_REMOTE_ACCEPT=land run || fail "no runnerFaults: $(tail -5 "$fx/err")"
[[ $(reported 677) == landed* && $(local_checks) == 1 && $(posts) == 0 ]] && grep -q "this claim is checked here" "$fx/err" || fail "no runnerFaults: $(reported 677), local $(local_checks), posts $(posts)"

fi
# 68. slowPassed: a file owed a second try (slow) or with runner failures that the server accepts, and that then goes
# back for another reason (here: no push this run), reports slowPassed (its counts cleared), as the local path; one
# that lands sends none (land, in a wave). Check mode: the accept is checked here, the local path sets it. A file that
# was neither slow nor failed sends none; a deferral for a runner failure is not a pass.
if want 68; then
setup; printf '%s
' "681 statements/p1.lean alice fine-p1" "682 statements/p2.lean bob fine-p2" "683 statements/p3.lean carol fine-p3" | claim
slow 681 1; runf 682 2
SITE_REMOTE_ACCEPT=land SITE_PUSH_MAX=0 run || fail "passed: $(tail -5 "$fx/err")"
[[ $(reported 681) == defer* && $(flags 681) == slowPassed && $(reported 682) == defer* && $(flags 682) == slowPassed &&
   $(reported 683) == defer* && -z $(flags 683) && $(local_checks) == 1 && $(cat "$fx/calls") == statements/p1.lean ]] ||
  fail "passed: $(reported 681) [$(flags 681)] / $(reported 682) [$(flags 682)] / $(reported 683) [$(flags 683)], local $(local_checks)"
setup; echo 6 > "$MOCK_LF/delay"
printf '%s
' "684 statements/p4.lean alice fine-p4" "685 statements/p5.lean bob straggler-p5" | claim; slow 684 1; runf 685 1
SITE_REMOTE_ACCEPT=land BATCH_WAVE_SECONDS=1 run || fail "passed, landed: $(tail -5 "$fx/err")"
[[ $(reported 684) == landed* && $(reported 685) == landed* ]] || fail "passed, landed: $(reported 684) / $(reported 685)"
! jq -e 'select((.seq == 684 or .seq == 685) and (.slowPassed or .runnerFault or .slow))' "$MOCK_SITE/reports.log" > /dev/null || fail "passed, landed: flags $(grep -E '"seq": ?68[45]' "$MOCK_SITE/reports.log")"
grep -q "wave: reported" "$fx/err" || fail "passed, landed: no wave report"
setup; echo "686 statements/p6.lean alice fine-p6" | claim; slow 686 1
SITE_PUSH_MAX=0 run || fail "passed, check: $(tail -5 "$fx/err")"
[[ $(reported 686) == defer* && $(flags 686) == slowPassed && $(local_checks) == 1 ]] || fail "passed, check: $(reported 686) [$(flags 686)], local $(local_checks)"

# --- rebased on site-second-try 63bac52: slowPassed whenever the counts are numbers; SITE_RUNNER_FAULTS decimal --------
fi
# 69. SITE_RUNNER_FAULTS with a leading zero is decimal (08: eight): a file with 3 runner failures goes back again with
# runnerFault (not checked here). SITE_SECOND_TRY=0 with counts given: the claim is checked here and a pass of a file
# with counts that goes back still sends slowPassed (counts never outlive a pass), as tools/site_batch.sh.
if want 69; then
setup; echo "691 statements/f1.lean alice flaky" | claim; runf 691 3
SITE_RUNNER_FAULTS=08 SITE_REMOTE_ACCEPT=land run || fail "runner max 08: $(tail -5 "$fx/err")"
[[ $(reported 691) == defer* && $(flags 691) == runnerFault && $(local_checks) == 0 ]] && grep -q "a runner failure (4 of 8)" "$fx/err" ||
  fail "runner max 08: $(reported 691) [$(flags 691)], local $(local_checks)"
setup; printf '%s\n' "692 statements/p1.lean alice fine-p1" "693 statements/p2.lean bob fine-p2" | claim; slow 692 1; runf 693 2
SITE_SECOND_TRY=0 SITE_REMOTE_ACCEPT=land SITE_PUSH_MAX=0 run || fail "second try off, passed: $(tail -5 "$fx/err")"
[[ $(reported 692) == defer* && $(flags 692) == slowPassed && $(reported 693) == defer* && $(flags 693) == slowPassed && $(posts) == 0 ]] ||
  fail "second try off, passed: $(reported 692) [$(flags 692)] / $(reported 693) [$(flags 693)], posts $(posts)"

# --- round 10 (Codex 1-3, Antigravity 1-6, nits) ----------------------------------------------------------------------
fi
# 71. (Codex 2) A file that has had SITE_RUNNER_FAULTS runner failures is checked here before anything is sent, never
# sent; and the wait for the server ends by the run's deadline less SITE_CHECK_MAX (and 60 s), so its check here can
# still start while the server is slow to fail another file (a straggler whose verdict would come after the deadline,
# as a gateway timeout): that file goes back (no runnerFault, not the server's doing), the capped one lands. Without
# the reservation the wait ran to the deadline less SITE_REMOTE_TAIL and the capped file went back unchecked.
if want 71; then
setup; echo 400 > "$MOCK_LF/delay"
printf '%s\n' "711 statements/c1.lean alice fine-c1" "712 statements/c2.lean bob straggler-c2" | claim; runf 711 3
SITE_DEADLINE=$(( $(date +%s) + 140 )) SITE_CHECK_MAX=20 SITE_REMOTE_TRY_TIMEOUT=60 SITE_REMOTE_TAIL=5 SITE_REMOTE_ACCEPT=land run ||
  fail "capped, slow server: $(tail -5 "$fx/err")"
[[ $(reported 711) == landed* && $(local_checks) == 1 ]] || fail "capped, slow server: $(reported 711) [$(flags 711)], local $(local_checks)"
[[ $(reported 712) == "defer no verdict from the checking server in this run: tried again" && -z $(flags 712) ]] || fail "capped, slow server: $(reported 712) [$(flags 712)]"
[[ $(jq -sc '[.[].files[].id]' "$MOCK_LF/posts.log") == '["s712"]' ]] || fail "capped, slow server: posts $(jq -sc '[.[].files[].id]' "$MOCK_LF/posts.log")"
grep -q "the time left is kept for the files checked here" "$fx/err" || fail "capped, slow server: no reservation logged"

fi
# 72. (Codex 3, Antigravity 2-3) Only a check that reached Lean is a runner failure. A lease that expired cancels the
# queued jobs of a batch (job.failed, verdict null): none is charged a runner failure, whatever its count; a sync busy
# (main checkout behind oma_commit), leanfast's daemon not answering (exit 75), the checker that could not start, a
# lock wait that ran out: the server's doing (r_infra, no runnerFault). The audit marker line that did not elaborate
# (after the compile step: a crafted file can cause it) stays a runner failure.
if want 72; then
setup
printf '%s\n' "721 statements/e1.lean alice leaseexp-e1" "722 statements/e2.lean bob leaseexp-e2" "723 statements/e3.lean carol leaseexp-e3" \
  "724 statements/e4.lean dave leaseexp-e4" "725 statements/e5.lean erin syncbusy-e5" "726 statements/e6.lean frank noserver-e6" \
  "727 statements/e7.lean gina nostart-e7" "728 proofs/s2.lean hal auditmark-s2" "729 statements/e9.lean ivy lockwait-e9" | claim
runf 721 2; runf 725 2
SITE_REMOTE_ACCEPT=land run || fail "no Lean: $(tail -5 "$fx/err")"
for q in 721 722 723 724; do
  [[ $(reported $q) == "defer the checking server did not run its check (lease expired): tried again" && -z $(flags $q) ]] || fail "lease expired: $q $(reported $q) [$(flags $q)]"
done
[[ $(reported 725) == "defer the checking server did not run its check (server: main checkout is behind oma_commit"*"(sync busy)): tried again" && -z $(flags 725) ]] ||
  fail "sync busy: $(reported 725) [$(flags 725)]"
[[ $(reported 726) == "defer the checking server did not run its check (leanfast: no server answered): tried again" && -z $(flags 726) ]] || fail "rc 75: $(reported 726) [$(flags 726)]"
[[ $(reported 727) == "defer the checking server did not run its check (server: cannot start the checker"* && -z $(flags 727) ]] || fail "no start: $(reported 727) [$(flags 727)]"
[[ $(reported 728) == "defer the checking server could not check it (server: the audit marker line did not elaborate): tried again" && $(flags 728) == runnerFault ]] ||
  fail "audit marker: $(reported 728) [$(flags 728)]"
[[ $(reported 729) == "defer the checking server did not run its check (timeout: waited over 1500 s for the module build lock): tried again" && -z $(flags 729) ]] ||
  fail "lock wait: $(reported 729) [$(flags 729)]"
(( $(local_checks) == 0 )) && ! grep -q "a runner failure" <(grep -v 'audit marker' "$fx/err") || fail "no Lean: local $(local_checks), $(grep 'a runner failure' "$fx/err")"
# (a lease expired past the receipt's week: rejected, saying so, as any infra deferral; never a runnerFault)
setup; echo "720 statements/e0.lean alice leaseexp-e0" | claim; old 720; runf 720 2
SITE_REMOTE_ACCEPT=land run || fail "lease expired, week: $(tail -5 "$fx/err")"
[[ $(reported 720) == "rejected the checking server did not run its check (lease expired): tried again (waited a week)" ]] || fail "lease expired, week: $(reported 720)"

fi
# 73. (Antigravity 1) A parity fault (main's tools/check.sh changed since lts-check was reviewed against it: the server
# cannot vouch) is checked here at once, as a lint fault: no runnerFault, no deferral, in both modes.
if want 73; then
setup; printf '%s\n' "731 statements/q1.lean alice paritychg-q1" "732 proofs/s2.lean bob paritychg-s2" | claim; runf 732 2
SITE_REMOTE_ACCEPT=land run || fail "parity changed: $(tail -5 "$fx/err")"
[[ $(reported 731) == landed* && $(reported 732) == landed* && -z $(flags 731) && -z $(flags 732) && $(local_checks) == 2 ]] ||
  fail "parity changed: $(reported 731) [$(flags 731)] / $(reported 732) [$(flags 732)], local $(local_checks)"
grep -q "statements/q1.lean (receipt 731): the checking server cannot vouch for it" "$fx/err" || fail "parity changed: not logged"
setup; echo "733 statements/q3.lean alice paritychg-q3" | claim
run || fail "parity changed, check: $(tail -5 "$fx/err")"
[[ $(reported 733) == landed* && -z $(flags 733) && $(local_checks) == 1 ]] || fail "parity changed, check: $(reported 733) [$(flags 733)], local $(local_checks)"

fi
# 74. (Antigravity 4) slowPassed only for a pass of what the claim meant to check: a file owed a second try that the
# server accepts against a statement that reached main after the claim began (r_ctx_rej: not START's) is no pass:
# plan() refuses it (r_ctx_same) and it goes back with its count kept (no slowPassed); also when plan() is never
# reached (no push this run). The same accept against the prerequisites meant (case 68) still sends slowPassed.
if want 74; then
for pm in 60 0; do
  setup; echo "741 proofs/s9.lean alice p-s9" | claim; runf 741 1   # (round 11: a slow file is checked here, never sent)
  git -C "$fx/seed" checkout -q -b envc; echo "s9" > "$fx/seed/statements/s9.lean"; git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm envc
  git -C "$fx/seed" checkout -q main; git -C "$fx/seed" rev-parse envc > "$MOCK_LF/env"
  echo "git -C '$fx/seed' push -q 'file://$fx/origin.git' envc:main" > "$MOCK_LF/onpost"
  SITE_PUSH_MAX=$pm SITE_REMOTE_ACCEPT=land run || fail "not a pass ($pm): $(tail -5 "$fx/err")"
  [[ $(reported 741) == defer* && -z $(flags 741) && $(site_commits) == 0 ]] || fail "not a pass ($pm): $(reported 741) [$(flags 741)]"
  grep -q "proofs/s9.lean (receipt 741): the checking server's accept was against prerequisites this claim did not mean: not a pass" "$fx/err" || fail "not a pass ($pm): not logged"
done

fi
# 75. (Antigravity 5) SITE_SECOND_TRY=0 with SITE_REMOTE_WAVES=1: the remote path is off entirely: no request at all to
# the checking server (no capacity call, no lease renewal), the claim checked here.
if want 75; then
setup; echo "751 statements/n1.lean alice fine-n1" | claim
SITE_SECOND_TRY=0 SITE_REMOTE_ACCEPT=land run || fail "second try off: $(tail -5 "$fx/err")"
[[ $(reported 751) == landed* && $(local_checks) == 1 && ! -s $MOCK_LF/calls.log ]] && grep -q "SITE_SECOND_TRY=0: the checking server is not used" "$fx/err" ||
  fail "second try off: $(reported 751), local $(local_checks), calls $(cat "$MOCK_LF/calls.log" 2>/dev/null | wc -l)"

fi
# 76. (Antigravity 6) A check here that gives no verdict for a file with 3 runner failures (never sent: checked here)
# is a fault (the site's MAX_ATTEMPTS), not a fourth runnerFault. runnerFaults null, or "0" (a string): not the
# second-try site's numbers, so the claim is checked here (as with none), no runnerFault, no slowPassed.
if want 76; then
setup; echo "761 statements/l1.lean alice localnov-l1" | claim; runf 761 3
SITE_REMOTE_ACCEPT=land run || fail "local no verdict at 3: $(tail -5 "$fx/err")"
[[ $(reported 761) == "fault the checker printed no verdict" && -z $(flags 761) && $(posts) == 0 ]] || fail "local no verdict at 3: $(reported 761) [$(flags 761)], posts $(posts)"
for rf in null '"0"'; do
  setup; printf '%s\n' "762 statements/l2.lean alice fine-l2" "763 statements/l3.lean bob localnov-l3" | claim
  jq --argjson f "$rf" 'map(. + {runnerFaults: $f})' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
  SITE_REMOTE_ACCEPT=land run || fail "runnerFaults $rf: $(tail -5 "$fx/err")"
  [[ $(reported 762) == landed* && $(posts) == 0 && -z $(flags 762) ]] && grep -q "the site gives no slow/attempts/runnerFaults counts: this claim is checked here" "$fx/err" ||
    fail "runnerFaults $rf: $(reported 762) [$(flags 762)], posts $(posts)"
  [[ $(reported 763) != defer* && -z $(flags 763) ]] || fail "runnerFaults $rf, no verdict: $(reported 763) [$(flags 763)]"
done

# --- round 11 (Codex 1-3, Antigravity 1-5, SITE_NO_LOCAL_LEAN) -----------------------------------------------------------
fi
# 77. SITE_NO_LOCAL_LEAN=1 (a rented runner: no submission's Lean, ever). Without the checking server in land mode the
# claim is refused before anything (exit 9: no claim, no request to the server). In land mode nothing is checked here:
# every file that would be (a runner-fault cap, a check alone owed, a lint, parity or audit fault, an accept that is
# not pinned, the bytes not UTF-8) goes back unchecked, "needs hosted runner: <why>", with needsLocal, keeping its
# place (no slow, runnerFault or keep; never rejected for its week); a proof whose statement in the claim needs one
# waits with it (no needsLocal of its own); SITE_REMOTE_FAULT=local is taken as defer; the files the server decides land
# or are rejected as before; the claim asks for noLocal.
if want 77; then
for v in "SITE_REMOTE_ACCEPT=check" "SITE_REMOTE_WAVES=0 SITE_REMOTE_ACCEPT=land" "SITE_SECOND_TRY=0 SITE_REMOTE_ACCEPT=land"; do
  setup; echo "770 statements/n1.lean alice fine-n1" | claim
  env $v SITE_NO_LOCAL_LEAN=1 bash -c 'WS="$1/ws" BC="$1/bc" LANES=2 bash "$1/repo/tools/site_batch.sh" > "$1/out" 2> "$1/err"' _ "$fx"; rc=$?
  (( rc == 9 )) && [[ $(local_checks) == 0 && ! -s $MOCK_LF/calls.log ]] && ! jq -e 'select(.action == "claim")' "$MOCK_SITE/requests.log" > /dev/null &&
    grep -q "SITE_NO_LOCAL_LEAN=1 (no Lean on this runner) needs the checking server in land mode" "$fx/err" || fail "no local, not land ($v): exit $rc, local $(local_checks)"
done
setup
printf '%s\n' "771 statements/h1.lean alice fine-h1" "772 statements/h2.lean bob fine-h2" "773 statements/h3.lean carol fine-h3" \
  "774 statements/h4.lean dave lintbad-h4" "775/s774 proofs/h4.lean dave p-h4" "776 statements/h6.lean erin paritychg-h6" \
  "777 proofs/s2.lean frank auditbare-s2" "778 statements/h8.lean gina unpinned-h8" "779 statements/h9.lean hal rejectme-h9" \
  "780 statements/h0.lean ivy flaky-h0" | claim
runf 772 3; slow 773 1; old 774; old 778
SITE_NO_LOCAL_LEAN=1 SITE_REMOTE_FAULT=local SITE_REMOTE_ACCEPT=land run || fail "no local: exit $RC: $(tail -5 "$fx/err")"
(( $(local_checks) == 0 )) || fail "no local: checked here: $(cat "$fx/calls")"
[[ $(reported 771) == landed* && $(reported 779) == rejected* ]] || fail "no local: the server's verdicts: $(reported 771) / $(reported 779)"
for q in 772 773 774 776 777 778; do
  [[ $(reported $q) == "defer needs hosted runner: "* && $(nl $q) == 1 && -z $(flags $q) ]] || fail "no local: $q $(reported $q) [$(flags $q)] needsLocal $(nl $q)"
done
[[ $(reported 772) == "defer needs hosted runner: 3 runner failures already (SITE_RUNNER_FAULTS 3)" && $(reported 773) == "defer needs hosted runner: owed a check alone (slow 1, attempt 1)" &&
   $(reported 776) == "defer needs hosted runner: the checking server cannot vouch for it"* && $(reported 777) == "defer needs hosted runner: the checking server could not read its axiom audit" ]] ||
  fail "no local, reasons: $(reported 772) / $(reported 773) / $(reported 776) / $(reported 777)"
[[ $(reported 775) == "defer its statements/h4.lean waits" && $(nl 775) == 0 ]] || fail "no local, dependent: $(reported 775) needsLocal $(nl 775)"
[[ $(reported 780) == "defer the checking server could not check it (leanfast: server crash): tried again" && $(flags 780) == runnerFault ]] ||
  fail "no local, SITE_REMOTE_FAULT=local taken as defer: $(reported 780) [$(flags 780)]"
[[ $(jq -sc '[.[].files[].id] | sort' "$MOCK_LF/posts.log") == '["s771","s774","s776","s777","s778","s779","s780"]' ]] || fail "no local: sent $(jq -sc '[.[].files[].id]' "$MOCK_LF/posts.log")"
jq -e 'select(.action == "claim" and .noLocal == true)' "$MOCK_SITE/requests.log" > /dev/null || fail "no local: the claim did not ask for noLocal"
! grep -q "the site does not leave the files that need a hosted runner out" "$fx/err" || fail "no local: the site's noLocal echo not read"
grep -q "SITE_REMOTE_FAULT=local is taken as defer" "$fx/err" || fail "no local: SITE_REMOTE_FAULT=local not logged"
# (round 12, Antigravity 3: the site echoed noLocal, so it routes them to the hosted lanes: back soon, not in an hour)
jq -e 'select(.seq == 772) | (.retryAt | fromdateiso8601) - now | . > 200 and . < 400' "$MOCK_SITE/reports.log" > /dev/null || fail "no local: not back soon: $(grep '"seq": 772' "$MOCK_SITE/reports.log")"
# (the site without capacity: nothing claimed even with SITE_REMOTE_FAULT=local; a site that gives no counts: all back,
# nothing sent; an older site that ignores noLocal: said so)
setup; echo "781 statements/n1.lean alice fine-n1" | claim
LEANFAST_URL=http://127.0.0.1:9 SITE_NO_LOCAL_LEAN=1 SITE_REMOTE_FAULT=local SITE_REMOTE_ACCEPT=land run; rc=$RC
(( rc == 0 && $(local_checks) == 0 )) && grep -q "the checking server did not answer (capacity): nothing claimed" "$fx/err" || fail "no local, capacity down: exit $rc, local $(local_checks): $(tail -3 "$fx/err")"
setup; printf '%s\n' "782 statements/n2.lean alice fine-n2" "783 statements/n3.lean bob fine-n3" | claim; touch "$MOCK_SITE/nonolocal"
jq 'map(. + {runnerFaults: null})' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
SITE_NO_LOCAL_LEAN=1 SITE_REMOTE_ACCEPT=land run; (( RC == 7 )) || fail "no local, no counts: exit $RC (want 7: back off, round 12 Antigravity 7): $(tail -5 "$fx/err")"
[[ $(reported 782) == "defer needs hosted runner: the site gives no slow/attempts/runnerFaults counts" && $(nl 782) == 1 && $(nl 783) == 1 && $(posts) == 0 && $(local_checks) == 0 ]] ||
  fail "no local, no counts: $(reported 782) / $(nl 783), posts $(posts), local $(local_checks)"
grep -q "the site does not leave the files that need a hosted runner out of this claim (no noLocal): they go back again, every 3600s" "$fx/err" || fail "no local: an older site not said"
jq -e 'select(.seq == 782) | (.retryAt | fromdateiso8601) - now > 3000' "$MOCK_SITE/reports.log" > /dev/null || fail "no local: not back for an hour: $(grep 782 "$MOCK_SITE/reports.log")"

fi
# 78. (Codex 2) A file owed a check alone (a second try, slow >= 1; or its last attempt) is never sent to the server
# (where a second timeout was rejected without one): main's scheduling here, one alone a claim, the oldest first, the
# others back for a later claim; the rest of the claim goes to the server. (Under SITE_NO_LOCAL_LEAN=1: case 77.)
if want 78; then
setup
printf '%s\n' "785 statements/a1.lean alice slowpoke-a1" "786 statements/a2.lean bob fine-a2" "787 statements/a3.lean carol fine-a3" | claim
slow 785 1; jq 'map(if .seq == 786 then . + {attempts: 5} else . end)' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
SITE_REMOTE_ACCEPT=land run || fail "alone: $(tail -5 "$fx/err")"
[[ $(reported 785) == landed* && $(reported 786) == "defer waits for a batch where it can be checked alone" && $(reported 787) == landed* ]] ||
  fail "alone: $(reported 785) / $(reported 786) / $(reported 787)"
[[ $(cat "$fx/calls") == statements/a1.lean && $(jq -sc '[.[].files[].id]' "$MOCK_LF/posts.log") == '["s787"]' ]] && grep -q "statements/a1.lean: checked alone (slow 1, attempt 1)" "$fx/err" ||
  fail "alone: checked here $(cat "$fx/calls" 2>/dev/null), sent $(jq -sc '[.[].files[].id]' "$MOCK_LF/posts.log")"

fi
# 79. (Codex 3) SITE_RUNNER_FAULTS=0: every file is at its cap before it is sent (runnerFaults 0 >= 0): checked here,
# never sent, as main's cap of 0 (no runner failure deferred).
if want 79; then
setup; echo "791 statements/z1.lean alice fine-z1" | claim
SITE_RUNNER_FAULTS=0 SITE_REMOTE_ACCEPT=land run || fail "cap 0: $(tail -5 "$fx/err")"
[[ $(reported 791) == landed* && $(local_checks) == 1 && $(posts) == 0 ]] && grep -q "0 runner failures already: checked here, not sent" "$fx/err" ||
  fail "cap 0: $(reported 791), local $(local_checks), posts $(posts)"

fi
# 80. (Antigravity 1, 2, 5) Classification only by what lts-check writes itself. A file whose Lean output has a line
# "leanfast: no server answered" (lts-check copies its leanfast lines into the reason, after "leanfast: "; Lean exited 0)
# ran Lean: a runner failure, not r_infra (exit 75's own result has exit_code 75: case 72). A timeout reading main's
# proof for the shortest-proof rule (fetched lazily) never reached Lean: r_infra. A fault reading the axiom audit's
# output: checked here (check.sh's audit), never a runner failure.
if want 80; then
setup
printf '%s\n' "801 statements/g1.lean alice forgeleanfast-g1" "802 proofs/s2.lean bob shortread-s2" "803 proofs/s3.lean carol auditbare-s3" | claim
SITE_REMOTE_ACCEPT=land run || fail "classification: $(tail -5 "$fx/err")"
[[ $(reported 801) == "defer the checking server could not check it (leanfast: no server answered): tried again" && $(flags 801) == runnerFault ]] ||
  fail "forged leanfast line: $(reported 801) [$(flags 801)]"
[[ $(reported 802) == "defer the checking server did not run its check (timeout: reading the proof on main over 60 s (shortest-proof rule)): tried again" && -z $(flags 802) ]] ||
  fail "shortest read: $(reported 802) [$(flags 802)]"
[[ $(reported 803) == landed* && -z $(flags 803) && $(cat "$fx/calls") == proofs/s3.lean ]] || fail "audit: $(reported 803) [$(flags 803)], local $(cat "$fx/calls" 2>/dev/null)"

fi
# 71b. (Codex 1, Antigravity 4) The time kept for the checks here is not spent by other work: a wave that would wait a
# push gap past the wait's end lands nothing then (the rest lands after the checks here), and the cancels at the end of
# the wait have 30 s in all (three DELETEs of 9 s answered 500 for each of three batches took 90 s, past the time kept).
if want 71b; then
setup; echo 400 > "$MOCK_LF/delay"; echo 1 > "$MOCK_LF/room"; echo 9 > "$MOCK_LF/deletefail"; echo 9 > "$MOCK_LF/deleteslow"
printf '%s\n' "715 statements/c5.lean alice fine-c5" "716 statements/c6.lean bob straggler-c6" "717 statements/c7.lean carol straggler-c7" \
  "718 statements/c8.lean dave straggler-c8" "719 statements/c9.lean erin fine-c9" | claim; runf 719 3
date +%s > "$fx/stamp"
SITE_DEADLINE=$(( $(date +%s) + 140 )) SITE_CHECK_MAX=20 SITE_REMOTE_TRY_TIMEOUT=60 SITE_REMOTE_TAIL=5 SITE_REMOTE_MIN_PART=1 BATCH_WAVE_SECONDS=2 \
  BATCH_PUSH_GAP=100 BATCH_PUSH_STAMP="$fx/stamp" SITE_REMOTE_ACCEPT=land run || fail "kept time: $(tail -5 "$fx/err")"
[[ $(reported 719) == landed* && $(reported 715) == landed* && $(cat "$fx/calls") == statements/c9.lean ]] ||
  fail "kept time: $(reported 719) / $(reported 715), local $(cat "$fx/calls" 2>/dev/null): $(grep -E 'wave|kept|cancel' "$fx/err" | tail -5)"
grep -q "wave: the push gap (.*) runs into the time kept for the checks here: the rest lands after them" "$fx/err" || fail "kept time: the wave did not stop at the time kept"
grep -q "error: could not cancel batch .* on the checking server (HTTP 0): tried again later" "$fx/err" || fail "kept time: the cancels not cut at 30 s"
(( $(site_commits) == 1 )) || fail "kept time: $(site_commits) landing commits (want 1, after the checks here)"
fi
# 71c. (round 12, Codex 1) Every step of a wave is cut at the time kept for the checks here, the push included: a wave
# that starts long before the wait's end, whose push takes 130 s (a pre-receive hook that waits, then refuses), is cut
# at that end, not after it; the file at the runner-fault cap is still checked here, and both files land after that
# check (the push cut there did not land). Before: the push ran 130 s into the time kept, and the capped file went back.
if want 71c; then
setup
printf '%s\n' "721 statements/d5.lean alice fine-d5" "722 statements/d9.lean erin fine-d9" | claim; runf 722 3
cat > "$fx/origin.git/hooks/pre-receive" <<EOF
#!/usr/bin/env bash
if [[ -e "$fx/slowpush" ]]; then rm -f "$fx/slowpush"; sleep 130 & echo \$! > "$fx/slowpush.pid"; wait; exit 1; fi
exit 0
EOF
chmod +x "$fx/origin.git/hooks/pre-receive"; touch "$fx/slowpush"; t0=$(date +%s)
SITE_DEADLINE=$(( t0 + 150 )) SITE_CHECK_MAX=20 SITE_REMOTE_TRY_TIMEOUT=60 SITE_REMOTE_TAIL=5 BATCH_WAVE_SECONDS=2 SITE_REMOTE_ACCEPT=land run ||
  fail "slow push: $(tail -5 "$fx/err")"
kill "$(cat "$fx/slowpush.pid" 2>/dev/null)" 2>/dev/null
[[ $(reported 722) == landed* && $(reported 721) == landed* && $(cat "$fx/calls" 2>/dev/null) == statements/d9.lean ]] ||
  fail "slow push: $(reported 722) / $(reported 721), local $(cat "$fx/calls" 2>/dev/null): $(grep -E 'wave|kept|push' "$fx/err" | tail -5)"
grep -q "wave: the push of 1 files cut (found on main later if it landed): the time left is kept for the checks here: the rest lands after them" "$fx/err" ||
  fail "slow push: the push not cut at the time kept: $(grep -E 'wave|push' "$fx/err" | tail -4)"
(( $(date +%s) - t0 < 120 )) || fail "slow push: the run took $(( $(date +%s) - t0 )) s"

# --- rebased on main (shared open-batch map, lane groups, timing logs) ---------------------------------------------------
fi
# 70. Timing logs: each verdict from the checking server is followed by the times of its check there, as a check here
# is by its `check times:` line (tools/site_batch.sh log_times), in its key=value form: wall (elapsed_ms), lint, build,
# lean (lts-check's lint_ms, build_ms, lean_ms), each only as a whole number; none, no line. Never a line of the
# result's log (round 11, Antigravity 1: the log is the submission's output: a forged `check times: nothing claimed`
# would have been copied into this log, where tools/site_lane.sh reads "nothing claimed"). A file the server accepts
# and that is then checked here (check mode) gets both lines: the server's and the local check's.
if want 70; then
setup
printf '%s\n' "701 statements/t1.lean alice fine-t1-timesline" "702 statements/t2.lean bob fine-t2" "703 statements/t3.lean carol fine-t3-notimes" \
  "705 statements/t5.lean dave fine-t5-forgetimes" | claim
SITE_REMOTE_ACCEPT=land run || fail "times: $(tail -5 "$fx/err")"
[[ $(reported 701) == landed* && $(reported 702) == landed* && $(reported 703) == landed* && $(reported 705) == landed* ]] || fail "times: $(reported 701) / $(reported 702) / $(reported 703) / $(reported 705)"
grep -qxE '[0-9:]{8} statements/t1\.lean \(receipt 701\) times: checking server: wall=12\.34 lint=0\.21 build=3\.00 lean=8\.00' "$fx/err" &&
  grep -qxE '[0-9:]{8} statements/t2\.lean \(receipt 702\) times: checking server: wall=4\.32' "$fx/err" &&
  ! grep -qE 'statements/t3\.lean \(receipt 703\) times:' "$fx/err" || fail "times: $(grep ' times: ' "$fx/err")"
# (the forged line: its words nowhere in this log; only the numbers, the lint_ms that is not one left out)
grep -qxE '[0-9:]{8} statements/t5\.lean \(receipt 705\) times: checking server: wall=4\.32' "$fx/err" &&
  ! grep -qE "nothing claimed|the site's queue is empty|check times" "$fx/err" || fail "times, forged: $(grep -E ' times: |nothing claimed|queue is empty' "$fx/err")"
# (and tools/site_lane.sh reads only whole lines of this log as the claim's own: a forged one inside a line never counts)
printf '%s\n' "12:00:00 statements/x.lean (receipt 1): rejected leanfast: nothing claimed" "12:00:01 x: the site's queue is empty" > "$fx/lanelog"
! grep -qxE "$(sed -n 's/^  if grep -qxE "\(.*\)" "\$BC.site.log"; then$/\1/p' "$here/tools/site_lane.sh")" "$fx/lanelog" || fail "site_lane.sh: a forged line inside another taken for the claim's own"
printf '%s\n' "12:00:02 the checking server did not answer (capacity): nothing claimed" > "$fx/lanelog"
grep -qxE "$(sed -n 's/^  if grep -qxE "\(.*\)" "\$BC.site.log"; then$/\1/p' "$here/tools/site_lane.sh")" "$fx/lanelog" || fail "site_lane.sh: its own 'nothing claimed' line not read"
setup; printf '%s\n' "check times: wall 2s cpu 1s mem 100M" > "$fx/times"
sed -i 's|^echo .{"verdict":"accepted","reason":"official"}.$|cat "'"$fx"'/times" >\&2; &|' "$fx/check.sh"
echo "704 statements/t4.lean alice fine-t4" | claim
SITE_PUSH_MAX=0 run || fail "times, check: $(tail -5 "$fx/err")"
grep -qE 'statements/t4\.lean \(receipt 704\) times: checking server: wall=4\.32$' "$fx/err" &&
  grep -qE 'statements/t4\.lean \(receipt 704\) times: wall 2s cpu 1s mem 100M$' "$fx/err" || fail "times, check: $(grep ' times: ' "$fx/err")"
sed -i 's|^cat "'"$fx"'/times" >&2; ||' "$fx/check.sh"

echo
fi
# 81. OMA_NO_LOCAL_CHECKS=1 (the rented runner's own hard switch, from its environment; SITE_NO_LOCAL_LEAN 0 or unset):
# it implies SITE_NO_LOCAL_LEAN=1 and forces SITE_REMOTE_ACCEPT=land and SITE_REMOTE_FAULT=defer (the variables say
# check and local here). Without the checking server (SITE_REMOTE_WAVES not 1, a LEANFAST_* missing, SITE_SECOND_TRY=0):
# exit 9, nothing claimed or sent; the server down at capacity: nothing claimed. With it, nothing is checked here: every
# route that would check here goes back unchecked, "needs hosted runner: <why>", needsLocal, no try (no slow,
# runnerFault or keep; never rejected for its week): a shorter proof replacing one on main, an accept without parity,
# one without env_pinned, a lint fault, a file that is not valid UTF-8, the runner-fault cap, a check alone owed; a
# proof whose statement goes back waits with it; a server fault is a deferral (runnerFault), never a check here; the
# server's own verdicts land (land forced) or are rejected; run_phases' checks do not start.
if want 81; then
oma=(OMA_NO_LOCAL_CHECKS=1 SITE_NO_LOCAL_LEAN=0 SITE_REMOTE_ACCEPT=check SITE_REMOTE_FAULT=local)
for v in "SITE_REMOTE_WAVES=0" "LEANFAST_URL=" "LEANFAST_KEY_ID=" "LEANFAST_SECRET=" "SITE_SECOND_TRY=0" "-u SITE_REMOTE_WAVES"; do
  setup; echo "810 statements/n1.lean alice fine-n1" | claim
  # shellcheck disable=SC2086  # (word-split on purpose)
  env $v "${oma[@]}" bash -c 'WS="$1/ws" BC="$1/bc" LANES=2 bash "$1/repo/tools/site_batch.sh" > "$1/out" 2> "$1/err"' _ "$fx"; rc=$?
  (( rc == 9 )) && [[ $(local_checks) == 0 && ! -s $MOCK_LF/calls.log ]] && ! jq -e 'select(.action == "claim")' "$MOCK_SITE/requests.log" > /dev/null &&
    grep -q "SITE_NO_LOCAL_LEAN=1 (OMA_NO_LOCAL_CHECKS=1, this runner's own switch: no Lean on this runner) needs the checking server" "$fx/err" ||
    fail "OMA_NO_LOCAL_CHECKS=1, no server ($v): exit $rc, local $(local_checks): $(tail -2 "$fx/err")"
done
setup; echo "809 statements/n1.lean alice fine-n1" | claim
env LEANFAST_URL=http://127.0.0.1:9 "${oma[@]}" bash -c 'WS="$1/ws" BC="$1/bc" LANES=2 bash "$1/repo/tools/site_batch.sh" > "$1/out" 2> "$1/err"' _ "$fx"; rc=$?
(( rc == 0 && $(local_checks) == 0 )) && grep -q "the checking server did not answer (capacity): nothing claimed" "$fx/err" &&
  ! jq -e 'select(.action == "claim")' "$MOCK_SITE/requests.log" > /dev/null || fail "OMA_NO_LOCAL_CHECKS=1, capacity down: exit $rc: $(tail -3 "$fx/err")"
setup
echo "theorem s2 : True := trivial" > "$fx/seed/proofs/s2.lean"; git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm p2; git -C "$fx/seed" push -q "file://$fx/origin.git" main
printf '%s\n' "811 proofs/s2.lean alice p-s2" "812 statements/k2.lean bob noparity-k2" "813 statements/k3.lean carol unpinned-k3" \
  "814 statements/k4.lean dave lintbad-k4" "815/s814 proofs/k4.lean dave p-k4" "816 statements/k6.lean erin notutf8-k6" \
  "817 statements/k7.lean frank fine-k7" "818 statements/k8.lean gina fine-k8" "819 statements/k9.lean hal flaky-k9" \
  "820 statements/k0.lean ivy fine-k0" "821 statements/kr.lean jay rejectme-kr" | claim
runf 817 3; slow 818 1; old 812; old 814; old 816
# (a file that is not valid UTF-8: the site's JSON cannot carry one, so iconv is made to say so for this one)
mkdir -p "$fx/bin-iconv"; real_iconv=$(command -v iconv)
printf '%s\n' '#!/usr/bin/env bash' 'c=$(cat; printf x); c=${c%x}' "if [[ \$c == *notutf8* ]]; then exit 1; fi" "printf '%s' \"\$c\" | '$real_iconv' \"\$@\"" > "$fx/bin-iconv/iconv"
chmod +x "$fx/bin-iconv/iconv"
PATH="$fx/bin-iconv:$PATH" env -u SITE_NO_LOCAL_LEAN OMA_NO_LOCAL_CHECKS=1 SITE_REMOTE_ACCEPT=check SITE_REMOTE_FAULT=local \
  bash -c 'WS="$1/ws" BC="$1/bc" LANES=2 bash "$1/repo/tools/site_batch.sh" > "$1/out" 2> "$1/err"' _ "$fx"; rc=$?
(( rc == 0 || rc == 6 )) || fail "OMA_NO_LOCAL_CHECKS=1: exit $rc: $(tail -5 "$fx/err")"
(( $(local_checks) == 0 )) || fail "OMA_NO_LOCAL_CHECKS=1: checked here: $(cat "$fx/calls")"
grep -q "OMA_NO_LOCAL_CHECKS=1: no Lean on this runner; SITE_NO_LOCAL_LEAN=1, SITE_REMOTE_ACCEPT=land and SITE_REMOTE_FAULT=defer forced" "$fx/err" ||
  fail "OMA_NO_LOCAL_CHECKS=1: the forced settings not logged"
[[ $(reported 820) == landed* && $(reported 821) == rejected* ]] || fail "OMA_NO_LOCAL_CHECKS=1: land forced, the server's verdicts: $(reported 820) / $(reported 821)"
for q in 811 812 813 814 816 817 818; do
  [[ $(reported $q) == "defer needs hosted runner: "* && $(nl $q) == 1 && -z $(flags $q) ]] || fail "OMA_NO_LOCAL_CHECKS=1: $q $(reported $q) [$(flags $q)] needsLocal $(nl $q)"
done
want=("811 it replaces a file on main" "812 the checking server's accept has no parity checks" "813 the checking server's accept does not say its environment was pinned"
  "814 the checking server's lint failed" "816 not valid UTF-8" "817 3 runner failures already (SITE_RUNNER_FAULTS 3)" "818 owed a check alone (slow 1, attempt 1)")
for w in "${want[@]}"; do
  [[ $(reported "${w%% *}") == "defer needs hosted runner: ${w#* }"* ]] || fail "OMA_NO_LOCAL_CHECKS=1, ${w%% *}: $(reported "${w%% *}")"
done
[[ $(reported 815) == "defer its statements/k4.lean waits" && $(nl 815) == 0 ]] || fail "OMA_NO_LOCAL_CHECKS=1, dependent: $(reported 815) needsLocal $(nl 815)"
[[ $(reported 819) == "defer the checking server could not check it (leanfast: server crash): tried again" && $(flags 819) == runnerFault && $(nl 819) == 0 ]] ||
  fail "OMA_NO_LOCAL_CHECKS=1, a server fault (SITE_REMOTE_FAULT=local forced to defer): $(reported 819) [$(flags 819)]"
jq -e 'select(.action == "claim" and .noLocal == true)' "$MOCK_SITE/requests.log" > /dev/null || fail "OMA_NO_LOCAL_CHECKS=1: the claim did not ask for noLocal"
grep -q "the checks here do not start" "$fx/err" || fail "OMA_NO_LOCAL_CHECKS=1: run_phases not stopped: $(tail -3 "$fx/err")"
# (OMA_NO_LOCAL_CHECKS=0 is off: the claim in check mode is checked here, as before)
setup; echo "822 statements/k1.lean alice fine-k1" | claim
OMA_NO_LOCAL_CHECKS=0 SITE_REMOTE_ACCEPT=check run || fail "OMA_NO_LOCAL_CHECKS=0: exit $RC: $(tail -3 "$fx/err")"
[[ $(reported 822) == landed* && $(local_checks) == 1 ]] || fail "OMA_NO_LOCAL_CHECKS=0: $(reported 822), local $(local_checks)"

# --- round 12 (Codex 1-2, 4-5; Antigravity 3, 7) -------------------------------------------------------------------------
fi
# 82. (Codex 2) A runner with Lean whose checking server is down or full claims only the submissions with a file that
# needs a check with Lean on a runner (needsLocalOnly; at most SITE_NEEDS_LOCAL_MAX, 10) and checks them here, as on
# main (a check alone owed, then its proof): they drain while the server cannot take the rest, whose files the claim
# never gets. An older site that does not echo needsLocalOnly: said so, its claim checked here. A runner without Lean
# claims nothing then.
if want 82; then
for how in down full; do
  setup
  printf '%s\n' "821/sL statements/l1.lean alice fine-l1" "822/sL proofs/l1.lean alice p-l1" | claim; slow 821 1
  mv "$MOCK_SITE/claim.json" "$MOCK_SITE/claim_local.json"; echo "828 statements/n9.lean zed fine-n9" | claim
  if [[ $how == down ]]; then cap=(LEANFAST_URL=http://127.0.0.1:9); else echo 0 > "$MOCK_LF/room"; cap=(); fi
  env "${cap[@]}" SITE_NEEDS_LOCAL_MAX=4 SITE_REMOTE_ACCEPT=land bash -c 'WS="$1/ws" BC="$1/bc" LANES=2 bash "$1/repo/tools/site_batch.sh" > "$1/out" 2> "$1/err"' _ "$fx"; rc=$?
  (( rc == 0 )) && [[ $(reported 821) == landed* && $(reported 822) == landed* && -z $(reported 828) && $(local_checks) == 2 && $(posts) == 0 ]] ||
    fail "needsLocalOnly ($how): exit $rc, $(reported 821) / $(reported 822) / $(reported 828), local $(local_checks), posts $(posts): $(tail -3 "$fx/err")"
  jq -e 'select(.action == "claim" and .needsLocalOnly == true and .n == 4 and .noLocal != true)' "$MOCK_SITE/requests.log" > /dev/null &&
    ! jq -e 'select(.action == "claim" and .needsLocalOnly != true)' "$MOCK_SITE/requests.log" > /dev/null || fail "needsLocalOnly ($how): $(grep claim "$MOCK_SITE/requests.log")"
  grep -q "only files that need a check with Lean on a runner (needsLocal) are claimed, up to 4, and checked here" "$fx/err" || fail "needsLocalOnly ($how): not logged"
  ! grep -q "an older site" "$fx/err" || fail "needsLocalOnly ($how): the echo not read"
done
setup; echo "829 statements/n8.lean zed fine-n8" | claim; touch "$MOCK_SITE/nolocalonly"
LEANFAST_URL=http://127.0.0.1:9 SITE_REMOTE_ACCEPT=land run || fail "needsLocalOnly, older site: $(tail -3 "$fx/err")"
[[ $(reported 829) == landed* && $(local_checks) == 1 ]] && grep -q "the site does not know needsLocalOnly (an older site): this claim, of at most 10 files, is checked here" "$fx/err" ||
  fail "needsLocalOnly, older site: $(reported 829), local $(local_checks)"
setup; echo 0 > "$MOCK_LF/room"; echo "827 statements/n7.lean zed fine-n7" | claim
SITE_NO_LOCAL_LEAN=1 SITE_REMOTE_ACCEPT=land run; rc=$RC
(( rc == 0 && $(local_checks) == 0 )) && grep -q "the checking server has a full queue (room 0): nothing claimed" "$fx/err" &&
  ! jq -e 'select(.action == "claim")' "$MOCK_SITE/requests.log" > /dev/null || fail "no local, room 0: exit $rc: $(tail -3 "$fx/err")"

fi
# 83. (Antigravity 3, Codex 4) needsLocal stays on every deferral of a file that still needs a check with Lean on a
# runner, whatever runner had it: on a hosted lane, the files owed a check alone beyond the claim's one (and one the
# server timed out, owed one now), and a file to be checked here for a reason of its own (a lint fault) that the run's
# deadline or a landing that stopped (stop=closed) left unchecked; never on a file checked, or without such a reason.
if want 83; then
setup
printf '%s\n' "831 statements/m1.lean alice fine-m1" "832 statements/m2.lean bob fine-m2" "833 statements/m3.lean carol slowpoke-m3" \
  "834 statements/m4.lean dave fine-m4" | claim; slow 831 1; slow 832 1
SITE_REMOTE_ACCEPT=land run || fail "alone extras: $(tail -5 "$fx/err")"
[[ $(reported 831) == landed* && $(reported 834) == landed* && $(local_checks) == 1 && $(nl 834) == 0 ]] || fail "alone extras: $(reported 831) / $(reported 834), local $(local_checks)"
[[ $(reported 832) == "defer waits for a batch where it can be checked alone" && $(nl 832) == 1 ]] || fail "alone extras: $(reported 832) needsLocal $(nl 832)"
[[ $(flags 833) == slow && $(nl 833) == 1 ]] || fail "a first timeout on the server: $(reported 833) [$(flags 833)] needsLocal $(nl 833)"
setup; echo 25 > "$MOCK_LF/delay"; echo "835 statements/m5.lean erin straggler-lintbad-m5" | claim
SITE_DEADLINE=$(( $(date +%s) + 75 )) SITE_CHECK_MAX=55 SITE_REMOTE_TRY_TIMEOUT=60 SITE_REMOTE_TAIL=5 SITE_REMOTE_ACCEPT=land run || fail "deadline: $(tail -5 "$fx/err")"
[[ $(reported 835) == "defer the run's deadline came before this file was checked: tried again" && $(nl 835) == 1 && $(local_checks) == 0 ]] ||
  fail "a lint fault left unchecked by the deadline: $(reported 835) needsLocal $(nl 835), local $(local_checks)"
setup
printf '%s\n' '#!/usr/bin/env bash' 'echo "GH006: Protected branch update failed for refs/heads/main." >&2; exit 1' > "$fx/origin.git/hooks/pre-receive"
chmod +x "$fx/origin.git/hooks/pre-receive"
printf '%s\n' "836 statements/m6.lean frank fine-m6" "837 statements/m7.lean gina lintbad-m7" | claim
# (round 13: 836 comes with a stored needsLocal; the server's accept is a check, so its deferral clears it)
jq 'map(if .seq == 836 then . + {needsLocal: true} else . end)' "$MOCK_SITE/claim.json" > "$fx/cj" && mv "$fx/cj" "$MOCK_SITE/claim.json"
SITE_REMOTE_ACCEPT=land run || fail "stop=closed: $(tail -5 "$fx/err")"
[[ $(reported 837) == "defer the claim's landing stopped before it was checked: tried again" && $(nl 837) == 1 && $(local_checks) == 0 ]] ||
  fail "stop=closed: $(reported 837) needsLocal $(nl 837), local $(local_checks)"
[[ $(reported 836) == "defer main refuses every push"* && $(nl 836) == 0 ]] || fail "stop=closed, the accepted file: $(reported 836) needsLocal $(nl 836)"

fi
# 84. (Antigravity 3, Codex 5) A file given back for a hosted runner comes back soon when the site echoes noLocal (it
# routes them: SITE_NO_LOCAL_ROUTED_RETRY, 300 s), not before SITE_NO_LOCAL_RETRY (3600 s) when it does not. Whole
# numbers from the environment with leading zeros (0800, 0090, 0900) are decimal: no arithmetic error, the report sent.
if want 84; then
setup; echo "841 statements/o1.lean alice fine-o1" | claim; runf 841 3; touch "$MOCK_SITE/nonolocal"
SITE_NO_LOCAL_LEAN=1 SITE_NO_LOCAL_RETRY=0800 SITE_DEADLINE=$(( $(date +%s) + 7200 )) SITE_CHECK_MAX=0900 SITE_REMOTE_ACCEPT=land run || fail "SITE_NO_LOCAL_RETRY=0800: exit $RC: $(tail -3 "$fx/err")"
[[ $(reported 841) == "defer needs hosted runner: "* && $(nl 841) == 1 ]] &&
  jq -e 'select(.seq == 841) | (.retryAt | fromdateiso8601) - now | . > 740 and . < 820' "$MOCK_SITE/reports.log" > /dev/null ||
  fail "SITE_NO_LOCAL_RETRY=0800: $(grep '"seq": 841' "$MOCK_SITE/reports.log")"
setup; echo "842 statements/o2.lean bob fine-o2" | claim; runf 842 3
SITE_NO_LOCAL_LEAN=1 SITE_NO_LOCAL_ROUTED_RETRY=0090 SITE_REMOTE_ACCEPT=land run || fail "SITE_NO_LOCAL_ROUTED_RETRY=0090: exit $RC: $(tail -3 "$fx/err")"
jq -e 'select(.seq == 842) | (.retryAt | fromdateiso8601) - now | . > 30 and . < 100' "$MOCK_SITE/reports.log" > /dev/null ||
  fail "SITE_NO_LOCAL_ROUTED_RETRY=0090: $(grep '"seq": 842' "$MOCK_SITE/reports.log")"

# --- round 13 (Codex 1-3) ------------------------------------------------------------------------------------------------
fi
# 85. (Codex 1) A slow read of the review files never runs a wave into the time kept for the checks here: the wave's
# bounded read (lu_flags) is cut, and plan() is then not reached (it would read the same blob again, with no limit): the
# wave stops, the capped file is checked here, and both land after that check. The review file's blob is read slowly
# (100 s) until the check here starts (it clears the slowness). Before: plan()'s read ran 100 s more, past the time
# kept and the run's deadline, and the capped file went back unchecked.
if want 85; then
setup
mkdir -p "$fx/seed/content"; echo '{"flagged": {}}' > "$fx/seed/content/open_review.json"
git -C "$fx/seed" add -A && git -C "$fx/seed" commit -qm review && git -C "$fx/seed" push -q "file://$fx/origin.git" main
rvb=$(git -C "$fx/seed" rev-parse HEAD:content/open_review.json); main0=$(git --git-dir="$fx/origin.git" rev-parse main)
realgit=$(command -v git); mkdir -p "$fx/slowgit"
printf '%s\n' '#!/usr/bin/env bash' \
  "if [[ \" \$* \" == *\" cat-file blob $rvb \"* && -e '$fx/slowflags' ]]; then date +%s >> '$fx/slowreads'; sleep 100; fi" \
  "exec '$realgit' \"\$@\"" > "$fx/slowgit/git"
chmod +x "$fx/slowgit/git"; rm -f "$fx/slowreads"; touch "$fx/slowflags"
printf '%s\n' "851 proofs/s2.lean alice p-s2" "852 statements/d8.lean erin fine-clearflags-d8" | claim; runf 852 3
t0=$(date +%s)
PATH="$fx/slowgit:$PATH" SITE_DEADLINE=$(( t0 + 150 )) SITE_CHECK_MAX=20 SITE_REMOTE_TRY_TIMEOUT=60 SITE_REMOTE_TAIL=5 BATCH_WAVE_SECONDS=2 \
  SITE_REMOTE_ACCEPT=land run || fail "slow flags: $(tail -5 "$fx/err")"
[[ $(reported 852) == landed* && $(reported 851) == landed* && $(cat "$fx/calls" 2>/dev/null) == statements/d8.lean ]] ||
  fail "slow flags: $(reported 852) / $(reported 851), local $(cat "$fx/calls" 2>/dev/null): $(grep -E 'wave|kept|flags' "$fx/err" | tail -5)"
grep -q "wave: the review flags not read in time: the time left is kept for the checks here: the rest lands after them" "$fx/err" ||
  fail "slow flags: the wave did not stop: $(grep -E 'wave|flags' "$fx/err" | tail -4)"
[[ $(grep -c . "$fx/slowreads" 2>/dev/null) == 1 ]] || fail "slow flags: $(grep -c . "$fx/slowreads" 2>/dev/null) slow reads (want 1, the bounded one)"
(( $(date +%s) - t0 < 120 )) || fail "slow flags: the run took $(( $(date +%s) - t0 )) s"

fi
# 86. (Codex 2) The files that must be checked here (a check alone owed, the runner-fault cap) and their prerequisites
# are checked first, before any other file checked here: a statement whose lint failed on the server (checked here,
# 80 s) does not spend the time kept for the capped proof first. Before: statements first, the capped proof went back
# ("the run's deadline came before this file was checked").
if want 86; then
setup
printf '%s\n' "861 statements/u1.lean alice lintbad-slowlocal-u1" "862 proofs/s3.lean bob p-s3" | claim; runf 862 3
SITE_DEADLINE=$(( $(date +%s) + 100 )) SITE_CHECK_MAX=20 SITE_REMOTE_TRY_TIMEOUT=60 SITE_REMOTE_TAIL=5 SITE_REMOTE_ACCEPT=land run ||
  fail "first the capped: $(tail -5 "$fx/err")"
[[ $(reported 862) == landed* && $(reported 861) == landed* && $(tr '\n' ' ' < "$fx/calls" 2>/dev/null) == "proofs/s3.lean statements/u1.lean " ]] ||
  fail "first the capped: $(reported 862) / $(reported 861), local $(tr '\n' ' ' < "$fx/calls" 2>/dev/null)"
grep -q "first the 1 files that must be checked here and their prerequisites, then the rest" "$fx/err" || fail "first the capped: not logged"

fi
# 87. (Codex 3) The site gives each file's stored needsLocal in the claim; the runner keeps it on any deferral of a file
# it did not check, so the fallback of a runner with Lean (the server down: needsLocalOnly, no remote path) never drops
# it: the filing-order map not built (the claim's files back, exit 4; reported before second_try_ok was set: no unset
# variable) keeps it on the marked file with no counts, never adds it to an unmarked one; a marked file checked here
# that goes back (a runner failure, below the cap) has it cleared.
if want 87; then
setup
printf '%s\n' "871 statements/l7.lean alice fine-l7" "872/sB statements/l8.lean bob fine-l8" | claim
jq 'map(if .seq == 871 then . + {needsLocal: true} else . end)' "$MOCK_SITE/claim.json" > "$MOCK_SITE/claim_local.json"; rm -f "$MOCK_SITE/claim.json"
touch "$fx/ghfail"
LEANFAST_URL=http://127.0.0.1:9 SITE_REMOTE_ACCEPT=land run; rc=$RC
(( rc == 4 )) && [[ $(reported 871) == "defer the open batches could not be read (filing order)" && $(nl 871) == 1 && $(nl 872) == 0 && $(local_checks) == 0 ]] ||
  fail "needsLocal kept, no map: exit $rc, $(reported 871) needsLocal $(nl 871) / $(nl 872): $(tail -3 "$fx/err")"
! grep -q "unbound variable" "$fx/err" || fail "needsLocal kept, no map: $(grep "unbound variable" "$fx/err" | head -2)"
setup
printf '%s\n' "873 statements/l9.lean carol localnov-l9" "874/sD statements/la.lean dave fine-la" | claim
jq 'map(. + {needsLocal: true})' "$MOCK_SITE/claim.json" > "$MOCK_SITE/claim_local.json"; rm -f "$MOCK_SITE/claim.json"
LEANFAST_URL=http://127.0.0.1:9 SITE_REMOTE_ACCEPT=land run || fail "needsLocal, checked: exit $RC: $(tail -3 "$fx/err")"
[[ $(reported 874) == landed* && $(reported 873) == "defer the checker gave no verdict"* && $(flags 873) == runnerFault && $(nl 873) == 0 && $(local_checks) == 2 ]] ||
  fail "needsLocal, checked: $(reported 873) [$(flags 873)] needsLocal $(nl 873), $(reported 874), local $(local_checks)"

fi
# 88. (round 13, Antigravity 1) A renewal cut at the time kept for the checks here is not a lapsed lease: the wave
# waits a push gap up to 10 s before the wait's end (land_until), and its renewal then gets 503 (twice): queue_api stops
# before land_until (its next pause would pass it), the wave stops there as at every cut step, the capped file is
# checked here, and both land after it. Before: the empty renewal was read as a lapse (no checks here, the proof given
# back, its batch cancelled). (b) A real lapse (the site answers that the claim holds nothing) is still one.
if want 88; then
setup
printf '%s\n' "881 proofs/s2.lean alice p-s2" "882 statements/e9.lean erin fine-e9" | claim; runf 882 3
t0=$(date +%s); echo "$t0" > "$fx/stamp"; echo "$(( t0 + 50 )) $(( t0 + 70 ))" > "$MOCK_SITE/renew503"
SITE_DEADLINE=$(( t0 + 150 )) SITE_CHECK_MAX=20 SITE_REMOTE_TRY_TIMEOUT=60 SITE_REMOTE_TAIL=5 BATCH_WAVE_SECONDS=2 \
  BATCH_PUSH_GAP=60 BATCH_PUSH_STAMP="$fx/stamp" SITE_REMOTE_ACCEPT=land run || fail "renewal cut: $(tail -5 "$fx/err")"
[[ $(reported 882) == landed* && $(reported 881) == landed* && $(cat "$fx/calls" 2>/dev/null) == statements/e9.lean ]] ||
  fail "renewal cut: $(reported 882) / $(reported 881), local $(cat "$fx/calls" 2>/dev/null): $(grep -E 'wave|kept|lapse|queue' "$fx/err" | tail -5)"
grep -q "wave: the site's renewal cut: the time left is kept for the checks here: the rest lands after them" "$fx/err" ||
  fail "renewal cut: the wave did not stop at the cut: $(grep -E 'wave|lapse|queue' "$fx/err" | tail -4)"
! grep -q "its lease lapsed\|the claim's landing stopped" "$fx/err" || fail "renewal cut: taken for a lapse"
(( $(grep -c . "$MOCK_SITE/renew503.log" 2>/dev/null || echo 0) >= 2 )) || fail "renewal cut: the wave's renewal never answered 503"
(( $(site_commits) == 1 )) || fail "renewal cut: $(site_commits) landing commits (want 1, after the checks here)"
setup
printf '%s\n' "883 proofs/s2.lean alice p-s2" "884 statements/e8.lean erin fine-e8" | claim; runf 884 3; : > "$MOCK_SITE/lapsed"
SITE_DEADLINE=$(( $(date +%s) + 150 )) SITE_CHECK_MAX=20 SITE_REMOTE_TRY_TIMEOUT=60 SITE_REMOTE_TAIL=5 BATCH_WAVE_SECONDS=2 \
  SITE_REMOTE_ACCEPT=land run || fail "real lapse: $(tail -5 "$fx/err")"
grep -q "the claim holds nothing any more (its lease lapsed): nothing lands" "$fx/err" && [[ $(local_checks) == 0 && $(site_commits) == 0 ]] ||
  fail "real lapse: local $(local_checks), $(site_commits) commits: $(grep -E 'wave|lapse' "$fx/err" | tail -3)"

fi
# 89. (Guillaume, 8 Dec, the rented runner's first run: its three accepts were shorter proofs, all sent back for a hosted
# runner) A proof replacing one on main that the server accepted with the shortest-proof rule applied (replaces_main,
# "shortest" among its checks) against main's very file lands from the server, never checked here, credited as a
# modification. (b) Without replaces_main: checked here, as before. (c) The server weighed it against another version
# of main's proof (changed after the claim began: env_commit): the server's doing (r_infra), never landed, nothing checked
# here, main's newer proof kept. (e) An unrelated commit on main after the claim began, the server's env_commit (not
# fetched by the job yet): fetched, lands. (f) replaces_main without "shortest" among its checks: checked here
if want 89; then
seed_proof() {
  echo "theorem s2 : True := by trivial -- a long proof" > "$fx/seed/proofs/s2.lean"
  git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm p2; git -C "$fx/seed" push -q "file://$fx/origin.git" main
}
setup; seed_proof; echo "891 proofs/s2.lean alice p-s2 replacesmain" | claim
SITE_REMOTE_ACCEPT=land run || fail "89: $(tail -5 "$fx/err")"
[[ $(reported 891) == landed* && $(local_checks) == 0 && $(git --git-dir="$fx/origin.git" show main:proofs/s2.lean) == "p-s2 replacesmain" ]] ||
  fail "89: $(reported 891), local $(local_checks), main: $(git --git-dir="$fx/origin.git" show main:proofs/s2.lean)"
jq -e 'select(.receipt == 891 and .status == "modified")' "$MOCK_SITE/verdicts.log" > /dev/null || fail "89: credit not a modification: $(cat "$MOCK_SITE/verdicts.log" 2>/dev/null)"
setup; seed_proof; echo "892 proofs/s2.lean alice p-s2" | claim
SITE_REMOTE_ACCEPT=land run || fail "89b: $(tail -5 "$fx/err")"
[[ $(local_checks) == 1 && $(cat "$fx/calls") == proofs/s2.lean ]] || fail "89b: $(reported 892), local $(local_checks)"
setup; seed_proof; echo "893 proofs/s2.lean alice p-s2 replacesmain" | claim
echo "theorem s2 : True := trivial" > "$fx/seed/proofs/s2.lean"; git -C "$fx/seed" commit -qam p2b; git -C "$fx/seed" rev-parse HEAD > "$MOCK_LF/env"
echo "git -C '$fx/seed' push -q 'file://$fx/origin.git' main" > "$MOCK_LF/onpost"
SITE_REMOTE_ACCEPT=land run || fail "89c: $(tail -5 "$fx/err")"
own="defer its own path on the main the checking server checked it against is not the one this claim meant: checked again"
[[ $(reported 893) == "$own" && $(local_checks) == 0 && $(git --git-dir="$fx/origin.git" show main:proofs/s2.lean) == "theorem s2 : True := trivial" ]] ||
  fail "89c: $(reported 893), local $(local_checks), main: $(git --git-dir="$fx/origin.git" show main:proofs/s2.lean)"
# (d) the server weighed it against another proof on main (env_commit), main then back to START's proof: plan() sees no
# change, r_replace_meta's own path check (r_ctx_rej) does: the server's doing, nothing checked here
setup; seed_proof; echo "894 proofs/s2.lean alice p-s2 replacesmain" | claim
echo "theorem s2 : True := trivial" > "$fx/seed/proofs/s2.lean"; git -C "$fx/seed" commit -qam p2b; git -C "$fx/seed" rev-parse HEAD > "$MOCK_LF/env"
echo "theorem s2 : True := by trivial -- a long proof" > "$fx/seed/proofs/s2.lean"; git -C "$fx/seed" commit -qam p2c
echo "git -C '$fx/seed' push -q 'file://$fx/origin.git' main" > "$MOCK_LF/onpost"
SITE_REMOTE_ACCEPT=land run || fail "89d: $(tail -5 "$fx/err")"
[[ $(reported 894) == "$own" && $(local_checks) == 0 ]] || fail "89d: $(reported 894), local $(local_checks)"
setup; seed_proof; echo "895 proofs/s2.lean alice p-s2 replacesmain" | claim
echo "s9" > "$fx/seed/statements/s9.lean"; git -C "$fx/seed" add -A; git -C "$fx/seed" commit -qm s9; git -C "$fx/seed" rev-parse HEAD > "$MOCK_LF/env"
echo "git -C '$fx/seed' push -q 'file://$fx/origin.git' main" > "$MOCK_LF/onpost"
SITE_REMOTE_ACCEPT=land run || fail "89e: $(tail -5 "$fx/err")"
[[ $(reported 895) == landed* && $(local_checks) == 0 && $(git --git-dir="$fx/origin.git" show main:proofs/s2.lean) == "p-s2 replacesmain" ]] ||
  fail "89e: $(reported 895), local $(local_checks)"
setup; seed_proof; echo "896 proofs/s2.lean alice p-s2 replacesmain noshort" | claim
SITE_REMOTE_ACCEPT=land run || fail "89f: $(tail -5 "$fx/err")"
[[ $(local_checks) == 1 && $(cat "$fx/calls") == proofs/s2.lean ]] || fail "89f: $(reported 896), local $(local_checks)"

fi
# 90. (8 Dec, site-0 run 48232095370: 16 files, every push refused as a race for 15 minutes) Main moves between the
# landing's plan and its push (here: when its commit is made). (a) On a path none of the landing's: the landing is made
# again on main as it is now (retip) and lands at its first push, beside the other commit. (b) On its prerequisite: not
# re-tipped (planned again).
if want 90; then
mkdir -p "$fx/bin-git"; real_git=$(command -v git)
printf '%s\n' '#!/usr/bin/env bash' \
  'if [[ " $* " == *" commit-tree "* && -n ${MOVE_ONCE:-} && -e $MOVE_ONCE ]]; then rm -f "$MOVE_ONCE"; bash "$MOVE_CMD" > /dev/null 2>&1; fi' \
  "exec '$real_git' \"\$@\"" > "$fx/bin-git/git"; chmod +x "$fx/bin-git/git"
move() {   # move <path> <content> [subject]: a script that commits it on main, as another lander would
  printf 'cd %q && printf %%s %q > %q && %q add -A && %q commit -qm %q && %q push -q %q main\n' "$fx/seed" "$2" "$1" \
    "$real_git" "$real_git" "${3:-other}" "$real_git" "file://$fx/origin.git" > "$fx/move.sh"
  : > "$fx/move.once"
}
setup; echo "901 statements/n9.lean alice fine-n9" | claim; move statements/zz.lean zz
PATH="$fx/bin-git:$PATH" MOVE_ONCE="$fx/move.once" MOVE_CMD="$fx/move.sh" SITE_REMOTE_ACCEPT=land run || fail "90: $(tail -5 "$fx/err")"
[[ ! -e $fx/move.once && $(reported 901) == landed* ]] || fail "90: $(reported 901), moved: $([[ -e $fx/move.once ]] && echo no || echo yes)"
grep -q "main moved since the plan (1 paths, none of this landing's): the landing made on" "$fx/err" && ! grep -q "push 1 refused" "$fx/err" ||
  fail "90: not re-tipped: $(grep -E 'push|moved' "$fx/err" | tail -4)"
[[ $(git --git-dir="$fx/origin.git" show main:statements/zz.lean) == zz && $(git --git-dir="$fx/origin.git" show main:statements/n9.lean) == fine-n9 ]] || fail "90: main"
setup; echo "902/s902 proofs/s2.lean alice p-s2" | claim; move statements/s2.lean "s2, restated"
PATH="$fx/bin-git:$PATH" MOVE_ONCE="$fx/move.once" MOVE_CMD="$fx/move.sh" SITE_REMOTE_ACCEPT=land run || fail "90b: $(tail -5 "$fx/err")"
[[ ! -e $fx/move.once ]] && grep -q "main moved since the plan, on a path of this landing: planned again" "$fx/err" || fail "90b: $(grep -E 'push|moved' "$fx/err" | tail -4)"
[[ $(reported 902) != landed* ]] || fail "90b: landed on a statement it was not checked against: $(reported 902)"
# (c) Another landing ([site]) in between, with BATCH_PUSH_GAP: not re-tipped straight behind it: planned again after
# the gap, then lands (no push refused)
setup; echo "903 statements/n9.lean alice fine-n9" | claim; move statements/zz.lean zz "[site] 1 files from another claim"
PATH="$fx/bin-git:$PATH" MOVE_ONCE="$fx/move.once" MOVE_CMD="$fx/move.sh" BATCH_PUSH_GAP=4 BATCH_PUSH_STAMP="$fx/stamp" \
  SITE_REMOTE_ACCEPT=land run || fail "90c: $(tail -5 "$fx/err")"
grep -q "main moved since the plan, with another landing: planned again after the push gap" "$fx/err" &&
  grep -A30 "with another landing: planned again" "$fx/err" | grep -q "push gap: landing in" || fail "90c: gap skipped: $(grep -E 'push|moved' "$fx/err" | tail -4)"
[[ ! -e $fx/move.once && $(reported 903) == landed* ]] && ! grep -q "push 1 refused" "$fx/err" || fail "90c: $(reported 903): $(grep -E 'push|moved' "$fx/err" | tail -4)"
# (d) Main went back (reset to its parent) between plan and push: the commit made on the old main is never pushed (it
# would bring back what was removed); planned again on main as it is now
setup; echo "904 statements/n9.lean alice fine-n9" | claim; move statements/zz.lean zz; bash "$fx/move.sh" > /dev/null 2>&1   # (a main with a parent)
old=$(git --git-dir="$fx/origin.git" rev-parse main); git --git-dir="$fx/origin.git" rev-parse -q --verify main~1 > /dev/null || fail "90d: fixture main has no parent"
printf '%q --git-dir=%q update-ref refs/heads/main %q\n' "$real_git" "$fx/origin.git" "$old~1" > "$fx/move.sh"; : > "$fx/move.once"
PATH="$fx/bin-git:$PATH" MOVE_ONCE="$fx/move.once" MOVE_CMD="$fx/move.sh" SITE_REMOTE_ACCEPT=land run || fail "90d: $(tail -5 "$fx/err")"
grep -q "main went back (or was rewritten) since the plan: planned again" "$fx/err" || fail "90d: $(grep -E 'push|moved|went' "$fx/err" | tail -4)"
! git --git-dir="$fx/origin.git" merge-base --is-ancestor "$old" main || fail "90d: the commit on the old main was pushed (main brought back)"

fi
# 91. (9 Dec, 07:53:54-08:21:31Z: no pull request merged while the site lanes pushed every ~155 s) The merger's turn
# (tools/batch_lib.sh merger_yield_for, merger_push_ok): a landing pushes only in the BATCH_MERGER_OPEN seconds after it
# saw a NEW merger group appear while it was looking (released at once); a group first seen late (no look just before),
# whatever its commit time, gives no opening: it waits for the next, at most BATCH_MERGER_YIELD after the first sight;
# BATCH_MERGER_YIELD=0: no turns; a group built over BATCH_MERGER_IDLE ago: none
if want 91; then
merger_commit() {   # a merge commit on main as the merger's group makes, made $1 seconds ago
  local t; t=$(( $(date +%s) - $1 ))
  ( cd "$fx/seed" && git fetch -q "file://$fx/origin.git" main && git checkout -q -B "m$RANDOM" FETCH_HEAD && echo "$RANDOM" > "mfile$RANDOM" &&
    git add -A && git commit -qm side && b=$(git rev-parse HEAD) && git checkout -q -B mm FETCH_HEAD &&
    GIT_COMMITTER_DATE="@$t +0000" GIT_AUTHOR_DATE="@$t +0000" git merge -q --no-ff -m "mo-1 (#77$RANDOM)" "$b" &&
    git push -q "file://$fx/origin.git" HEAD:main ) > /dev/null 2>&1 || fail "91: the merger commit"
}
yrun() { BATCH_PUSH_GAP=1 BATCH_MERGER_OPEN=20 BATCH_MERGER_SLICE=1 BATCH_STARVED_GAP=${YSG:-0} SITE_REMOTE_ACCEPT=land run; }   # run is a function: no env
# (a) waiting since the current group, released by the next one, seen while looking
setup; echo "911 statements/n9.lean alice fine-n9" | claim; merger_commit 5; now=$(date +%s)
echo "$(git --git-dir="$fx/origin.git" rev-parse main) $(( now - 5 )) 0 $(( now - 1 ))" > "$fx/st91.merger"
( sleep 6; merger_commit 0 ) & mp=$!; t0=$(date +%s)
BATCH_PUSH_STAMP="$fx/st91" BATCH_MERGER_YIELD=60 yrun || fail "91: $(tail -5 "$fx/err")"
wait "$mp"; el=$(( $(date +%s) - t0 ))
grep -q "the merger's turn" "$fx/err" && [[ $(reported 911) == landed* ]] && (( el >= 5 && el < 45 )) ||
  fail "91: waits/release: ${el}s, $(grep -E "merger|push gap|landed" "$fx/err" | tail -3) / $(reported 911)"
(( $(git --git-dir="$fx/origin.git" log --first-parent --format=%s -3 main | grep -c '(#77') >= 2 )) &&
  [[ $(git --git-dir="$fx/origin.git" log --first-parent --format=%s -1 main) == '[site]'* ]] || fail "91: the landing did not follow the merger's next group: $(git --git-dir="$fx/origin.git" log --first-parent --format=%s -3 main)"
# (b) BATCH_MERGER_YIELD=0: no turns
setup; echo "912 statements/n9.lean alice fine-n9" | claim; merger_commit 5
BATCH_PUSH_STAMP="$fx/st91b" BATCH_MERGER_YIELD=0 yrun || fail "91b: $(tail -5 "$fx/err")"
! grep -q "the merger's turn" "$fx/err" && [[ $(reported 912) == landed* ]] || fail "91b: $(grep -E "merger" "$fx/err" | tail -2) / $(reported 912)"
# (c) a group built over BATCH_MERGER_IDLE ago: the merger idle since, no turn
setup; echo "913 statements/n9.lean alice fine-n9" | claim; merger_commit 100
BATCH_PUSH_STAMP="$fx/st91c" BATCH_MERGER_YIELD=30 BATCH_MERGER_IDLE=60 yrun || fail "91c: $(tail -5 "$fx/err")"
! grep -q "the merger's turn" "$fx/err" && [[ $(reported 913) == landed* ]] || fail "91c: $(grep -E "merger" "$fx/err" | tail -2) / $(reported 913)"
# (d) first sight late (no state: a job just started), the group built long before it was seen (commit time 50 s ago,
# over BATCH_MERGER_YIELD): no opening, it waits BATCH_MERGER_YIELD from the first sight, then lands
setup; echo "914 statements/n9.lean alice fine-n9" | claim; merger_commit 50; t0=$(date +%s)
BATCH_PUSH_STAMP="$fx/st91d" BATCH_MERGER_YIELD=12 yrun || fail "91d: $(tail -5 "$fx/err")"; el=$(( $(date +%s) - t0 ))
grep -q "the merger's turn" "$fx/err" && [[ $(reported 914) == landed* ]] && (( el >= 11 )) ||
  fail "91d: ${el}s, $(grep -E "merger" "$fx/err" | tail -2) / $(reported 914)"
# (e) merger_yield_for / merger_push_ok themselves: an opening only for a group seen right after a look; the push check
# refuses an unweighed group and a passed opening, allows inside the opening and after the yield
setup; merger_commit 5
git clone -q "file://$fx/origin.git" "$fx/ylib"
yl() { ( cd "$fx/ylib" && git fetch -q origin main && WS="$fx/ylib" BATCH_PUSH_GAP=1 BATCH_PUSH_STAMP="$fx/yl" BATCH_MERGER_YIELD=100 BATCH_MERGER_OPEN=30 \
  BATCH_MERGER_SLICE=20 bash -c 'source "$0"; '"$1"' FETCH_HEAD' "$fx/repo/tools/batch_lib.sh" ) 2>/dev/null; }
r=$(yl merger_yield_for); [[ $r == 20 ]] || fail "91e: late first sight: wait ${r:-none} (want 20)"
yl merger_push_ok && fail "91e: push allowed before the next group"
merger_commit 0; r=$(yl merger_yield_for); [[ $r == 0 ]] || fail "91e: a new group seen right after a look: wait ${r:-none} (want 0)"
yl merger_push_ok || fail "91e: push refused inside the opening"
r=$(yl 'f() { merger_push_ok "$1"; echo "$merger_push_s"; }; f'); (( r >= 10 && r <= 70 )) || fail "91e: push budget inside the opening: ${r:-none} (want 10-70)"
read -r a b c d < "$fx/yl.merger"; echo "$a $(( b - 40 )) $(( c - 40 )) $d" > "$fx/yl.merger"
yl merger_push_ok && fail "91e: push allowed after the opening passed"
merger_commit 0; yl merger_push_ok && fail "91e: push allowed on a group not weighed yet"
echo "$(git --git-dir="$fx/origin.git" rev-parse main) $(( $(date +%s) - 200 )) 0 $(( $(date +%s) - 200 ))" > "$fx/yl.merger"
yl merger_push_ok || fail "91e: push refused after the yield ended"
r=$(yl merger_yield_for); [[ $r == 0 ]] || fail "91e: yield past BATCH_MERGER_YIELD: ${r:-none}"
# (the clock stepped back: what was noted is weighed again from now, both functions agree: wait, no push)
echo "$(git --git-dir="$fx/origin.git" rev-parse main) $(( $(date +%s) + 500 )) $(( $(date +%s) + 520 )) $(( $(date +%s) + 500 ))" > "$fx/yl.merger"
r=$(yl merger_yield_for); [[ $r == 20 ]] || fail "91e: clock back: wait ${r:-none} (want 20)"
yl merger_push_ok && fail "91e: clock back: push allowed while yielding"
# (the opening ends BATCH_MERGER_OPEN after the previous look's start, not after the new sight)
# (a group seen 40 s after the previous look: its opening ended 10 s ago, a wait)
t40=$(( $(date +%s) - 40 )); echo "$(git --git-dir="$fx/origin.git" rev-parse main) $(( t40 + 30 )) 0 $t40" > "$fx/yl.merger"
merger_commit 0; r=$(yl merger_yield_for); [[ $r == 20 ]] || fail "91e: a group seen 40 s after the previous look: wait ${r:-none} (want 20)"
read -r a b c d < "$fx/yl.merger"; (( c == t40 + 30 )) || fail "91e: the opening ends at ${c}, not 30 s after the previous look ($(( t40 + 30 )))"

# (f) the starved merger (9 Dec, 14:06-14:37Z: [site] landings every ~150-200 s once the yield for the 14:06:04Z group was
# over): while the merger's newest group was built over BATCH_MERGER_YIELD ago, landings keep BATCH_STARVED_GAP apart
# (gap_wait_for: the last [batch]/[site] landing on main, as the push gap); a recent group, or none in main's last 200
# first-parent commits: the push gap alone; BATCH_STARVED_GAP=0 or BATCH_MERGER_YIELD=0: the push gap alone
site_commit() {   # a [site] landing on main (one parent), dated $1 seconds ago
  local t; t=$(( $(date +%s) - $1 ))
  ( cd "$fx/seed" && git fetch -q "file://$fx/origin.git" main && git checkout -q -B "s$RANDOM" FETCH_HEAD && echo "$RANDOM" > "sfile$RANDOM" &&
    git add -A && GIT_COMMITTER_DATE="@$t +0000" GIT_AUTHOR_DATE="@$t +0000" git commit -qm "[site] 1 files (claim c1)" &&
    git push -q "file://$fx/origin.git" HEAD:main ) > /dev/null 2>&1 || fail "91f: the site commit"
}
gw() { ( cd "$fx/ylib" && git fetch -q origin main && WS="$fx/ylib" BATCH_PUSH_GAP=150 BATCH_PUSH_STAMP="$fx/gw" BATCH_MERGER_YIELD=${GY:-600} \
  BATCH_STARVED_GAP=${GS:-480} bash -c 'source "$0"; gap_wait_for FETCH_HEAD' "$fx/repo/tools/batch_lib.sh" ) 2>/dev/null; }
rm -f "$fx/gw"
merger_commit 700; site_commit 100
r=$(gw); (( r >= 375 && r <= 380 )) || fail "91f: starved merger (group 700 s old), [site] 100 s ago: gap ${r:-none} (want ~380)"
r=$(GS=0 gw); (( r >= 45 && r <= 50 )) || fail "91f: BATCH_STARVED_GAP=0: gap ${r:-none} (want ~50)"
r=$(GY=0 gw); (( r >= 45 && r <= 50 )) || fail "91f: BATCH_MERGER_YIELD=0: gap ${r:-none} (want ~50)"
r=$(GS=abc gw); (( r >= 45 && r <= 50 )) || fail "91f: BATCH_STARVED_GAP malformed: gap ${r:-none} (want ~50)"
merger_commit 60; site_commit 100
r=$(gw); (( r >= 45 && r <= 50 )) || fail "91f: a recent group (60 s): gap ${r:-none} (want ~50)"
merger_commit 700; site_commit 500
r=$(gw); [[ $r == 0 ]] || fail "91f: starved, [site] 500 s ago: gap ${r:-none} (want 0)"
# (g) a landing on a starved merger's main waits the starved gap, then lands
setup; echo "915 statements/n9.lean alice fine-n9" | claim; merger_commit 700; msha=$(git --git-dir="$fx/origin.git" rev-parse main); site_commit 5
now=$(date +%s); echo "$msha $(( now - 100 )) 0 $(( now - 100 ))" > "$fx/st91g.merger"; t0=$(date +%s)   # (its yield over)
YSG=12 BATCH_PUSH_STAMP="$fx/st91g" BATCH_MERGER_YIELD=60 yrun || fail "91g: $(tail -5 "$fx/err")"; el=$(( $(date +%s) - t0 ))
grep -q "push gap: landing in" "$fx/err" && [[ $(reported 915) == landed* ]] && (( el >= 6 && el < 40 )) ||
  fail "91g: ${el}s, $(grep -E "gap|landed" "$fx/err" | tail -2) / $(reported 915)"
# (h) a landing's own cap (SITE_LAND_YIELD_CAP, 12 Dec 00-07Z: 7 of 11 landings missed every opening and waited 34-39 min,
# the yield counted from each newest group so it never ran out): first sight late, BATCH_MERGER_YIELD 120, the cap 6 s:
# it waits ~6 s, not 120, then lands
setup; echo "916 statements/n9.lean alice fine-n9" | claim; merger_commit 50; t0=$(date +%s)
BATCH_PUSH_STAMP="$fx/st91h" BATCH_MERGER_YIELD=120 SITE_LAND_YIELD_CAP=6 yrun || fail "91h: $(tail -5 "$fx/err")"; el=$(( $(date +%s) - t0 ))
grep -q "the merger's turn" "$fx/err" && [[ $(reported 916) == landed* ]] && (( el >= 5 && el < 60 )) ||
  fail "91h: ${el}s, $(grep -E "merger" "$fx/err" | tail -2) / $(reported 916)"
! grep -q "opening passed while the push was prepared" "$fx/err" || fail "91h: a capped landing still waited for an opening before its push"
# (i) the cap counts from the landing's first real wait only: no wait yet (an opening, a push gap, a starved merger) uses
# none of it, however long ago the landing began; after a wait, SITE_LAND_YIELD_CAP from that wait; 0: no cap of its own
eval "$(sed -n '/^yield_capped() {/,/^}/p; /^yield_stamp() {/p' "$here/tools/site_batch.sh")"
declare -F yield_capped > /dev/null && declare -F yield_stamp > /dev/null || fail "91i: yield_capped/yield_stamp not found"
yield_t0=0; SITE_LAND_YIELD_CAP=2 yield_capped || fail "91i: no wait yet, yet capped"
yield_stamp; t=$yield_t0; SITE_LAND_YIELD_CAP=2 yield_capped || fail "91i: capped right after its first wait"
yield_stamp; [[ $yield_t0 == "$t" ]] || fail "91i: a later wait moved the start"
yield_t0=$(( $(date +%s) - 5 )); SITE_LAND_YIELD_CAP=2 yield_capped && fail "91i: not capped 5 s after its first wait (cap 2)"
SITE_LAND_YIELD_CAP=0 yield_capped || fail "91i: SITE_LAND_YIELD_CAP=0 capped"
yield_t0=0

fi
case_done
[[ -z $MINE ]] || (( ${CASES_RUN:-0} == $(wc -w <<< "$MINE") )) || fail "ran ${CASES_RUN:-0} cases of the $(( $(wc -w <<< "$MINE") )) selected"
if (( FAILS == 0 )); then echo "site batch remote: all checks passed"; else echo "site batch remote: $FAILS FAILED"; exit 1; fi
