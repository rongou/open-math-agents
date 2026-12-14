#!/usr/bin/env bash
# 13 Dec (merger under GitHub git-backend throttling): .github/merger-review-vote schedule, the job's bounded final
# drain, the back-off's git failures (counted once per burst), the expired receipts poll, review_vote's local reads.
set -u
cd "$(dirname "$0")/.."
fail=0
ok() { echo "ok: $*"; }; bad() { echo "FAIL: $*"; fail=1; }
ROOT=$(mktemp -d); trap 'kill $(jobs -p) 2>/dev/null; rm -rf "$ROOT"' EXIT; mkdir -p "$ROOT/base/.github"
fn() { sed -n "/^$1() {/,/^}/p" "$2"; }
eval "$(fn review_vote_schedule tools/merger_loop.sh)"
check() {  # $1 control content ('' = absent), $2 expected
  if [[ -z $1 ]]; then rm -f "$ROOT/base/.github/merger-review-vote"; else printf '%s\n' "$1" > "$ROOT/base/.github/merger-review-vote"; fi
  local got; got=$(review_vote_schedule)
  [[ $got == "$2" ]] && ok "schedule '$1' -> $got" || bad "schedule '$1' -> '$got', expected '$2'"
}
check '' '1800 1200'
check 'every 3600 600' '3600 600'
check $'# comment\n   \nevery 3600 600' '3600 600'
check 'every 3600 600   # hourly' '3600 600'
check 'off' '0 0'
check 'off # paused' '0 0'
check 'off 5' '1800 1200'
check 'every 300 600' '1800 1200'
check 'every 3600 5000' '1800 1200'
check 'every 3600 600 x' '1800 1200'
check 'every 03600 0600' '1800 1200'
check 'every 86400 60' '86400 60'
check 'every abc 600' '1800 1200'

# final drain: waits for the slots until its deadline, then stops what is left, together and at once
restart_log() { echo "$*" >> "$ROOT/drain.log"; }
finish_slot_sync() { :; }
eval "$(fn restart_procs tools/merger_loop.sh)"; eval "$(fn restart_kill tools/merger_loop.sh)"; eval "$(fn final_drain tools/merger_loop.sh)"
declare -a SPID=() SYNC_PIDS=()
now=$(date -u +%s)
stuck=(); for k in 1 2 3 4 5 6; do sleep 300 & SPID[$k]=$!; stuck+=($!); done   # six stuck workers
( sleep 2 ) & SPID[7]=$!                                 # one that finishes in time
MERGER_FINAL_KILL_GRACE=3 final_drain $(( now + 5 ))
t=$(( $(date -u +%s) - now ))
alive=0; for p in "${stuck[@]}"; do [[ -d /proc/$p ]] && alive=1; done
(( alive == 0 )) && ok "stuck workers stopped at the deadline" || bad "a stuck worker is still running"
[[ -z ${SPID[7]} ]] && ok "finished worker reaped" || bad "finished worker not reaped"
(( t >= 4 && t <= 12 )) && ok "six stopped together (${t}s, not 6 x grace)" || bad "drain took ${t}s"
(( $(grep -c 'stopped slot' "$ROOT/drain.log") == 6 )) && ok "each stop logged" || bad "stops not logged"
tail_block=$(sed -n '/^final_drain \$(( END/,/time is up/p' tools/merger_loop.sh)
grep -q 'MERGER_FINAL_DRAIN_AFTER_END:-1350' <<< "$tail_block" && ! grep -qE '^(wait_slots|wait *($|;|#))' <<< "$tail_block" &&
  [[ $(grep -n 'state_save' <<< "$tail_block" | head -1 | cut -d: -f1) -gt 1 ]] &&
  ok "drain capped after END, saves after it, no unbounded wait" || bad "job end: drain/saves/wait order"
# the throttled-push line goes to stderr (git_merge.log); stdout is captured by verdict_one.sh
grep -q 'echo "group push throttled by GitHub (HTTP 429)" >&2' tools/git_merge.sh && grep -q '\*"gitmon"\*' tools/git_merge.sh &&
  ok "throttled push named on stderr, gitmon refusals routed" || bad "throttled push line"
grep -q 'MERGER_SECONDS:-19500' tools/merger_loop.sh && ! grep -q 'MERGER_SECONDS:-20100' tools/merger_loop.sh &&
  ok "END 19500 s (1,800 s left for the drain and saves)" || bad "MERGER_SECONDS default"
grep -q '[[ -z ${END:-} ]] || (( $(date -u +%s) < END - ${MERGER_ADMIT_STOP_BEFORE_END:-180} )) || continue' tools/merger_loop.sh &&
  ok "no admission in the last 180 s before END" || bad "admission stop before END"
# an inherited job start without its source gets the checkout allowance once
( MERGER_JOB_START=2000000000; unset MERGER_JOB_START_FROM
  eval "$(sed -n '/^if \[\[ -n ${MERGER_JOB_START:-} && -z ${MERGER_JOB_START_FROM/,/^fi$/p' tools/merger_loop.sh)"
  [[ $MERGER_JOB_START == 1999999580 && $MERGER_JOB_START_FROM == inherited ]] ) &&
  ok "inherited job start corrected once" || bad "inherited job start not corrected"
grep -q 'timeout -k "${MERGER_WORKER_KILL_GRACE:-30}" 1200 bash "$B/tools/verdict_one.sh"' tools/merger_loop.sh &&
  ok "worker timeout has -k" || bad "worker timeout without -k"

# back-off: worker git failures and timeouts count, a group DEFER does not; one burst halves the cap once
source tools/merger_backoff.sh
printf 'use %s\n' $(( now + 3600 )) > "$ROOT/base/.github/merger-github-backoff"
W=$ROOT/w; mkdir -p "$W"; : > "$W/log.txt"; : > "$ROOT/gh-health.tsv"; : > "$ROOT/merger_out.txt"
printf 'cannot fetch the confirmed head\n' > "$W/git_merge.log"; github_backoff_record 3 "$W/log.txt"
printf 'group: durable group publication not confirmed\n' > "$W/git_merge.log"; github_backoff_record 3 "$W/log.txt"
: > "$W/git_merge.log"; github_backoff_record 124 "$W/log.txt"; github_backoff_record 137 "$W/log.txt"
printf 'group push throttled by GitHub (HTTP 429)\n' > "$W/git_merge.log"; github_backoff_record 3 "$W/log.txt"; : > "$W/git_merge.log"
echo 'gh: gitmon refuses to schedule us: fail-fast:network' > "$W/log.txt"; github_backoff_record 1 "$W/log.txt"
github_backoff_record 0 "$W/log.txt"
got=$(awk '{printf "%s", $2}' "$ROOT/gh-health.tsv")
[[ $got == FFFFFS ]] && ok "back-off marks $got" || bad "back-off marks '$got', expected FFFFFS"
: > "$ROOT/gh-health.tsv"; t0=$(date -u +%s)
for k in $(seq 10); do printf '%s F\n' "$t0" >> "$ROOT/gh-health.tsv"; done
GH_BACKOFF_CAP=0 GH_BACKOFF_LAST=0 GH_BACKOFF_PAUSE=0 GH_BACKOFF_SINCE=0
github_backoff_update "$t0" 40; c1=$GH_BACKOFF_CAP
GH_BACKOFF_LAST=0; github_backoff_update $(( t0 + 60 )) 40; c2=$GH_BACKOFF_CAP
[[ $c1 == 20 && $c2 == 20 ]] && ok "one burst halves once (40 -> $c1 -> $c2)" || bad "burst: 40 -> $c1 -> $c2"
printf '%s S\n' $(( t0 + 100 )) >> "$ROOT/gh-health.tsv"   # one fast success while the burst is still in the window
GH_BACKOFF_LAST=0; u0=$GH_BACKOFF_UNTIL; github_backoff_update $(( t0 + 120 )) 40
[[ $GH_BACKOFF_CAP == 20 && $GH_BACKOFF_UNTIL == "$u0" ]] && ok "one success does not lift a fresh step-down" || bad "lifted early: cap $GH_BACKOFF_CAP"

# writer receipts recovery polls only while the switch is live or expired less than a day ago
eval "$(fn writer_receipts_recent tools/merger_loop.sh)"
for c in "use $(( now - 86400 * 14 )):1" "use $(( now - 3600 )):0" "use $(( now + 3600 )):0" "off:1" ":1"; do
  if [[ -n ${c%:*} ]]; then printf '%s\n' "${c%:*}" > "$ROOT/base/.github/merger-writer-receipts"; else rm -f "$ROOT/base/.github/merger-writer-receipts"; fi
  writer_receipts_recent "$now"; rc=$?
  [[ $rc == "${c##*:}" ]] && ok "receipts '${c%:*}' -> $rc" || bad "receipts '${c%:*}' -> $rc"
done

# review_vote: local reads for misses, main for hits; only a 404 is "absent"; a throttled read stops the pass
python3 -I - <<'PY' || fail=1
import os, sys, json, tempfile, importlib.util
os.environ["REPO"] = "x/y"
sys.path.insert(0, "tools")
spec = importlib.util.spec_from_file_location("rv", "tools/review_vote.py"); rv = importlib.util.module_from_spec(spec); spec.loader.exec_module(rv)
d = tempfile.mkdtemp(); rv.ROOT = d
os.makedirs(os.path.join(d, "content")); json.dump({"checked": {"A": {"issue": 7}}}, open(os.path.join(d, rv.CR_PATH), "w"))
calls = []
def api(path, *a, **k):
    calls.append(path)
    if "proofs/GONE" in path: raise RuntimeError("gh: Not Found (HTTP 404)")
    if "commits?" in path: raise RuntimeError("GET " + path + ": HTTP 429")
    if "proofs/" in path: raise RuntimeError("gh: gitmon refuses to schedule us: fail-fast:network (HTTP 429)")
    return {"content": "eyJjaGVja2VkIjoge319", "sha": "s"}   # {"checked": {}}: the entry was removed on main
rv.api = api
assert rv.records(rv.CR_PATH, "B", ("checked", "flagged", "known")) == {"checked": {"A": {"issue": 7}}} and calls == []
assert rv.records(rv.SE_PATH, "B", ("entries",)) == {} and calls == []
assert rv.records(rv.CR_PATH, "A", ("checked",)) == {"checked": {}} and len(calls) == 1, calls   # stale hit -> main
os.makedirs(os.path.join(d, "proofs")); open(os.path.join(d, "proofs", "P1.lean"), "w").close()
assert rv.exists_on_main("proofs/P1.lean") is True and len(calls) == 1
assert rv.exists_on_main("proofs/GONE.lean") is False
try:
    rv.exists_on_main("proofs/erdos-404.lean"); raise SystemExit("FAIL: a 429 on a path with 404 in it read as absent")
except RuntimeError:
    pass
try:
    rv.proof_authors("P9"); raise SystemExit("FAIL: proof_authors swallowed a 429")
except RuntimeError:
    pass
try:
    rv.exists_on_main("proofs/P2.lean"); raise SystemExit("FAIL: a throttled read read as absent")
except RuntimeError as e:
    assert rv.THROTTLED.search(str(e))
for s, want in [("HTTP 429", 1), ("status 429", 1), ("429 Too Many Requests", 1), ("haproxy 429", 1),
                ("#429: error x", 0), ("erdos-429", 0), ("HTTP 404: Not Found", 0)]:
    assert bool(rv.THROTTLED.search(s)) == bool(want), s
# the pass: a throttled report stops it, pending findings are still committed
rv.list_reports = lambda: ([{"number": n, "updated_at": "t"} for n in (1, 2, 3)], [])
rv.load_state = lambda: {}; rv.save_state = lambda st: None
rv.order = lambda f, l, st: (f, 0, len(f))
rv.proposal_check.known_catalogue = lambda: (set(), None); rv.maintainer_reviewed = lambda: {}
seen, flushed = [], []
def process(it, ids, reviewed):
    seen.append(it["number"])
    if it["number"] == 1: rv.PENDING.append({"pid": "X"}); return "pending"
    raise RuntimeError("GET x: gh: gitmon refuses to schedule us: fail-fast:network")
rv.process = process
rv.flush = lambda: (flushed.append(len(rv.PENDING)) or ([], set()))
rv.main()
assert seen == [1, 2], seen
assert flushed and flushed[0] == 1, flushed
print("ok: review_vote local/live reads, 404-only absence, throttle stop with pending committed")
PY
(( fail == 0 )) && echo "merger quiet (13 Dec): all checks passed"
exit $fail
