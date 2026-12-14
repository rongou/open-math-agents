#!/usr/bin/env bash
# The pre-path deadline of tools/verdict_one.sh: a review that publishes no filing-order path within
# MERGER_PREPATH_DEADLINE seconds gives its turn up (exit 75) and leaves no read behind, even one that ignores TERM;
# a worker never both publishes a path and gives the turn up; nothing after a publish is stopped; a quick review is
# untouched; the merger's own `timeout` still ends a worker with TERM; and main_graph never lazy-fetches.
set -euo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d)
# Every process a case starts (the worker, its reads, their setsid children) carries PREPATH_TEST_CASE=<work dir>.
procs_of() {  # $1: a work dir prefix; prints the pids of live processes started for it
  local f
  for f in $(grep -lsz "^PREPATH_TEST_CASE=$1" /proc/[0-9]*/environ 2>/dev/null); do
    f=${f#/proc/}; f=${f%/environ}
    [[ $(awk '{print $3}' "/proc/$f/stat" 2>/dev/null) == Z ]] || echo "$f"
  done
}
cleanup() { local p; for p in $(procs_of "$T/"); do kill -KILL "$p" 2>/dev/null || :; done; rm -rf "$T"; }
trap cleanup EXIT
fail() { echo "FAIL: $*"; exit 1; }
mkdir -p "$T/bin"
cat > "$T/bin/gh" <<'GH'
#!/usr/bin/env bash
if [[ " $* " == *"/comments "* ]]; then
  sleep "${GH_COMMENT_DELAY:-0}"; touch "$PWD/commented"; exit 0
fi
case ${GH_STUB:-hang} in
  hang) exec bash -c 'sleep 300; :' ;;
  # TERM ignored (inherited by sleep), in a session of its own, under a parent that gh_get's timeout kills: only the
  # watchdog finds it (frozen first, or reparented to the subreaper worker), and only its KILL ends it.
  stubborn) setsid bash -c 'trap "" TERM; sleep 300; :' & wait ;;
  # a launcher that keeps starting reads, each in a session of its own
  spawner) exec bash -c 'while :; do setsid sleep 300 & sleep 0.003; done' ;;
  # a TERM-resistant launcher in its own session, holding a lock, that outlives its parent and keeps starting reads
  # in fresh sessions (each holding the lock and the worker's pipe)
  resistant) exec 9> "$PWD/held.lock"; flock 9
    setsid bash -c 'trap "" TERM; while :; do setsid sleep 300 & sleep 0.003; done' & wait ;;
  closed) awk '/^SigIgn:/ {print $2}' /proc/$$/status > "$PWD/sigign"
    printf '{"state":"closed","base":{"ref":"main"},"head":{"sha":"%s"}}\n' "$HEAD_SHA" ;;
  title) sleep "${GH_DELAY:-0}"
    printf '{"state":"open","title":"%s x","base":{"ref":"main"},"head":{"sha":"%s"}}\n' "$GH_TITLE" "$HEAD_SHA" ;;
esac
GH
chmod +x "$T/bin/gh"
setup() {  # $1 case name: a work dir with base/ (main's tools) and artifact/
  W=$T/$1; mkdir -p "$W/artifact" "$W/base"; ln -s "$ROOT/tools" "$W/base/tools"
  echo 12345 > "$W/artifact/pr.txt"; echo '{"verdict":"accepted"}' > "$W/artifact/verdict.json"
}
run() {  # $1 work dir, rest: env (and an outer command); prints the exit code
  local w=$1; shift
  echo "prepath: starting ${w##*/}" >&2
  ( cd "$w" && env PATH="$T/bin:$PATH" REPO=o/r RUN_URL=u RUN_ID=1 RUN_ATTEMPT=1 HEAD_SHA=$(printf 'a%.0s' {1..40}) \
      PREPATH_TEST_CASE="$w" MERGER_V2=1 MERGER_V3=1 OMA_ORDER_MODE=use OMA_ORDER_TICKET="$w/ticket" GH_GET_PAUSE=0 OMA_COMMENT_EVERY=0 \
      "$@" bash "$ROOT/tools/verdict_one.sh" ) > "$w/log.txt" 2>&1 \
    && echo 0 || echo $?
}
left() { procs_of "$T/$1"; }   # what a case left running (or stopped)
gone() { sleep 1; local l; l=$(left "$1"); [[ -z $l ]] || { ps -o pid,pgid,args -p ${l//$'\n'/,} || :; fail "$1: left running"; }; }

# 1. A read that hangs: the turn is given up after the deadline, exit 75, no path, nothing left running.
setup hang; t0=$SECONDS
rc=$(run "$T/hang" MERGER_PREPATH_DEADLINE=3 timeout -k 30 60)
(( rc == 75 )) || { cat "$T/hang/log.txt"; fail "hung read: exit $rc, want 75"; }
(( SECONDS - t0 <= 12 )) || fail "hung read took $(( SECONDS - t0 ))s"
grep -q 'filing order: no path published within 3s, gave up the turn' "$T/hang/log.txt" || { cat "$T/hang/log.txt"; fail "no give-up line"; }
grep -q 'prepathstop=' "$T/hang/log.txt" || fail "no prepathstop tick"
[[ ! -e $T/hang/ticket.path ]] || fail "hung read: a path was published"
gone hang
echo "ok 1 hung read gives the turn up"

# 2. A read that ignores TERM, in a session of its own whose parent dies: KILLed after the grace, still exit 75.
setup stubborn; t0=$SECONDS
rc=$(run "$T/stubborn" GH_STUB=stubborn MERGER_PREPATH_DEADLINE=2 timeout -k 30 60)
(( rc == 75 )) || { cat "$T/stubborn/log.txt"; fail "stubborn read: exit $rc, want 75"; }
(( SECONDS - t0 <= 11 )) || fail "stubborn read took $(( SECONDS - t0 ))s (the watchdog's KILL comes ~5 s after the deadline)"
gone stubborn
echo "ok 2 a read that ignores TERM is killed"

# 2b. A launcher starting reads while it is being stopped: none of them is left behind.
setup spawner; t0=$SECONDS
rc=$(run "$T/spawner" GH_STUB=spawner MERGER_PREPATH_DEADLINE=1 timeout -k 30 60)
(( rc == 75 )) || { cat "$T/spawner/log.txt"; fail "spawner: exit $rc, want 75"; }
(( SECONDS - t0 <= 14 )) || fail "spawner took $(( SECONDS - t0 ))s"
gone spawner
echo "ok 2b reads started during the stop are stopped too"

# 2c. A TERM-resistant launcher that outlives its parent and keeps starting reads: all of it is gone, the worker's
#     pipe is closed (it exits) and the lock it held is free.
setup resistant; t0=$SECONDS
rc=$(run "$T/resistant" GH_STUB=resistant MERGER_PREPATH_DEADLINE=1 timeout -k 30 60)
(( rc == 75 )) || { cat "$T/resistant/log.txt"; fail "resistant: exit $rc, want 75"; }
(( SECONDS - t0 <= 14 )) || fail "resistant took $(( SECONDS - t0 ))s"
gone resistant
flock -n "$T/resistant/held.lock" true || fail "resistant: the lock is still held"
echo "ok 2c a TERM-resistant launcher and everything it starts are killed"

# 2d. The merger's own timeout ends the worker while the watchdog is stopping its reads: nothing is left stopped.
# Bound a wedged watchdog as the real dispatcher does. A forced kill
# must still fail the exit-code assertion, and case 8 tests TERM alone.
setup outer
rc=$(run "$T/outer" GH_STUB=resistant MERGER_PREPATH_DEADLINE=1 timeout -k 30 3.25)
(( rc == 124 )) || { cat "$T/outer/log.txt"; fail "outer: exit $rc, want 124"; }
gone outer
echo "ok 2d the merger's timeout during the stop leaves nothing stopped"

# Do not align a simulated outer TERM with the watchdog's one-second
# polling boundary. Two CI runs stalled during these timing tests.
# Keep TERM inside the same window and bound cleanup as in merger_loop.
# A forced kill returns 137 and must fail the existing 124/75 assertions.
# 3. Path already published (an early rejection release): no watchdog, the slow read is the worker timeout's.
setup published; : > "$T/published/ticket.path"
rc=$(run "$T/published" MERGER_PREPATH_DEADLINE=2 timeout -k 30 6.25)
(( rc == 124 )) || fail "published path: exit $rc, want 124 (the outer timeout)"
echo "ok 3 no deadline once the path is published"

# 4. Off when the deadline is 0 or the order is not waited on (observe); armed in settle; "08" is a number.
setup off
rc=$(run "$T/off" MERGER_PREPATH_DEADLINE=0 timeout -k 30 6.25)
(( rc == 124 )) || fail "deadline 0: exit $rc, want 124"
setup observe
rc=$(run "$T/observe" OMA_ORDER_MODE=observe MERGER_PREPATH_DEADLINE=2 timeout -k 30 6.25)
(( rc == 124 )) || fail "observe: exit $rc, want 124"
setup settle
rc=$(run "$T/settle" OMA_ORDER_MODE=settle MERGER_PREPATH_DEADLINE=02 timeout -k 30 30)
(( rc == 75 )) || fail "settle: exit $rc, want 75"
setup octal
rc=$(run "$T/octal" MERGER_PREPATH_DEADLINE=08 timeout -k 30 4.25)
(( rc == 124 )) || fail "deadline 08: exit $rc, want 124 (8 s, not an error or the default)"
gone settle   # (octal ends by the outer timeout, which leaves its read to gh_get's own timeout, as before)
echo "ok 4 off at 0 and in observe, on in settle, decimal deadline"

# 5. A quick review ends normally and leaves no watchdog behind.
setup quick
rc=$(run "$T/quick" GH_STUB=closed MERGER_PREPATH_DEADLINE=30)
(( rc == 0 )) || { cat "$T/quick/log.txt"; fail "quick review: exit $rc"; }
gone quick
(( (16#$(cat "$T/quick/sigign") & 0x1000) == 0 )) || fail "the worker's children inherit an ignored SIGPIPE"
ls -A "$T/quick" | grep -q prepath-token && fail "token left behind"
echo "ok 5 quick review untouched"

# 6. Publish against the deadline, around the moment it passes: either the path is published and the review goes on
#    (exit 0, "skip: infrastructure"), or the turn is given up with no path (exit 75). Never a path and exit 75.
seen0=0 seen75=0
for d in 0.6 0.8 0.9 1.0 1.1 1.2 1.4 1.7; do
  setup "race$d"
  rc=$(run "$T/race$d" GH_STUB=title GH_TITLE='[infra]' GH_DELAY=$d MERGER_PREPATH_DEADLINE=1 timeout -k 30 30)
  if [[ -e $T/race$d/ticket.path ]]; then
    (( rc == 0 )) || { cat "$T/race$d/log.txt"; fail "race $d: path published but exit $rc"; }
  else
    (( rc == 75 )) || { cat "$T/race$d/log.txt"; fail "race $d: no path and exit $rc"; }
  fi
  gone "race$d"; echo "  race $d: exit $rc"
  (( rc == 0 )) && seen0=1 || seen75=1
done
(( seen0 && seen75 )) || fail "race: did not see both outcomes (0: $seen0, 75: $seen75)"
echo "ok 6 never a path and a give-up together"

# 7. Path published ([site] title), then the deadline passes while its comment is being sent: the comment finishes.
setup site
rc=$(run "$T/site" GH_STUB=title GH_TITLE='[site]' GH_COMMENT_DELAY=4 OMA_SITE_YIELD_MARKS="$T/site/marks" \
  MERGER_PREPATH_DEADLINE=2 timeout -k 30 30)
(( rc == 0 )) || { cat "$T/site/log.txt"; fail "site: exit $rc, want 0"; }
[[ -e $T/site/commented && $(cat "$T/site/ticket.path") == none ]] || { cat "$T/site/log.txt"; fail "site: comment cut or no path"; }
echo "ok 7 nothing after a publish is stopped"

# 8. The merger's own timeout (TERM, no -k) still ends a worker inside the window.
setup term; t0=$SECONDS
rc=$(run "$T/term" MERGER_PREPATH_DEADLINE=100 timeout 3.25)
(( rc == 124 )) || fail "outer timeout: exit $rc, want 124"
(( SECONDS - t0 <= 8 )) || fail "outer timeout took $(( SECONDS - t0 ))s"
echo "ok 8 TERM still ends the worker"

# 9. main_graph and the head reader never lazy-fetch (only the bounded fetch may reach GitHub).
n=$(grep -c 'git --no-lazy-fetch -C "\$HEAD_GRAPH" cat-file -e "\$1^{commit}"' "$ROOT/tools/verdict_one.sh" || :)
(( n == 2 )) || fail "main_graph: $n cat-file -e calls with --no-lazy-fetch, want 2"
! grep -E 'git -C "\$HEAD_GRAPH" (cat-file|log)' "$ROOT/tools/verdict_one.sh" || fail "a lazy read of the head graph"
grep -q 'GIT_NO_LAZY_FETCH=1 python3 -I base/tools/batch_heads.py files' "$ROOT/tools/verdict_one.sh" || fail "batch_heads.py files may lazy-fetch"
echo "ok 9 no lazy fetch before the path"
echo "all passed"
