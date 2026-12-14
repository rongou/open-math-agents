#!/usr/bin/env bash
# The dispatcher's refresh of main (tools/merger_loop.sh dispatcher_refresh/refresh) does not wait behind base.lock:
# while another holder has it the try returns at once and is retried in 5 s; once main has not been read for
# MERGER_REFRESH_FORCE seconds it waits as before; a failed lock wait or fetch is not a read of main (no stamp,
# retried with backoff); a fetch killed by its timeout leaves no lock file in base/; LAST_REFRESH is stamped on success.
set -euo pipefail
ROOT_REPO=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d)
holder=""
trap '[[ -z $holder ]] || kill "$holder" 2>/dev/null || :; rm -rf "$T"' EXIT
fail() { echo "FAIL: $*"; exit 1; }
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
awk '/^refresh\(\) \{/,/^\}/' "$ROOT_REPO/tools/merger_loop.sh" > "$T/fns.sh"
awk '/^dispatcher_refresh\(\) \{/,/^\}/' "$ROOT_REPO/tools/merger_loop.sh" >> "$T/fns.sh"
grep -q '^dispatcher_refresh() {' "$T/fns.sh" || fail "dispatcher_refresh not found"
cat >> "$T/fns.sh" <<'S'
review_tools_rev() { return 1; }
use_reviewed_checkout_revision() { :; }
load_held_batch_rows() { :; }
load_manual_pr_holds() { :; }
S
git init -q --bare -b main "$T/origin.git"
git init -q "$T/seed" && git -C "$T/seed" commit -q --allow-empty -m one && git -C "$T/seed" push -q "$T/origin.git" HEAD:main 2>/dev/null
ROOT=$T/root; mkdir -p "$ROOT"; git clone -q -b main "$T/origin.git" "$ROOT/base" 2>/dev/null
echo "$(date -u +%s)" > "$ROOT/base_gc_at"
one=$(git -C "$ROOT/base" rev-parse HEAD)
advance() { git -C "$T/seed" commit -q --allow-empty -m "$1" && git -C "$T/seed" push -q "$T/origin.git" HEAD:main 2>/dev/null; git -C "$T/seed" rev-parse HEAD; }
hold() {  # hold base.lock (shared, like a slot copy) in the background until release; returns once it is held
  rm -f "$T/held" "$T/release"
  ( flock -s 7; : > "$T/held"; while [[ ! -e $T/release ]]; do sleep 0.1; done ) 7>> "$ROOT/base.lock" & holder=$!
  for _ in $(seq 50); do [[ -e $T/held ]] && return 0; sleep 0.1; done; fail "holder never got the lock"
}
release() { : > "$T/release"; }
stamp_ago() { NOW=$(date -u +%s); LAST_REFRESH=$(( NOW - $1 )); }
source "$T/fns.sh"
REFRESH_RETRY_AT=0 REFRESH_SKIPPED=0 REFRESH_FAILS=0 REFRESH_YIELD=0
two=$(advance two)

# 1. Lock held: the try returns at once, nothing refreshed, retry in 5 s.
hold; stamp_ago 130; t0=$SECONDS; before=$LAST_REFRESH
if dispatcher_refresh; then fail "refreshed while base.lock was held"; fi
(( SECONDS - t0 <= 1 )) || fail "the try waited $(( SECONDS - t0 ))s"
(( REFRESH_RETRY_AT == NOW + 5 && REFRESH_SKIPPED == 1 && LAST_REFRESH == before )) || fail "retry/stamp wrong"
[[ $(git -C "$ROOT/base" rev-parse HEAD) == "$one" ]] || fail "base moved without the lock"
(( REFRESH_YIELD == 0 )) || fail "slot copies paused after one skip"
REFRESH_SKIPPED=2; dispatcher_refresh || :
(( REFRESH_YIELD == 1 )) || fail "slot copies not paused after 3 skips"
echo "ok 1 busy lock: skipped at once; slot copies pause from the third skip"

# 2. Forced (main unread past MERGER_REFRESH_FORCE): a lock wait that times out is a failure, not a read.
stamp_ago 700; before=$LAST_REFRESH
if MERGER_REFRESH_LOCK_WAIT=1 dispatcher_refresh; then fail "lock timeout counted as a refresh"; fi
(( REFRESH_YIELD == 0 )) || fail "lock timeout left slot copies paused"
(( LAST_REFRESH == before && REFRESH_FAILS == 1 && REFRESH_RETRY_AT >= NOW + 29 )) || fail "lock timeout: stamp/backoff wrong ($REFRESH_FAILS, $(( REFRESH_RETRY_AT - NOW )))"
grep -q 'refresh: failed (code 1), retried in 30s' "$ROOT/merger_out.txt" || fail "lock timeout not logged"
echo "ok 2 forced lock wait that times out: not a read, backoff"

# 3. Forced with the default wait: waits for the holder, refreshes, logs the skips, resets the counters.
stamp_ago 700; t0=$SECONDS
( sleep 1.5; release ) &
dispatcher_refresh || fail "forced refresh failed"
(( SECONDS - t0 >= 1 )) || fail "forced refresh did not wait for the lock"
[[ $(git -C "$ROOT/base" rev-parse HEAD) == "$two" ]] || fail "base not refreshed"
grep -q 'refresh: base.lock was busy, 3 tries skipped' "$ROOT/merger_out.txt" || fail "skips not logged"
grep -q 'refresh: main not read for 700s, waiting for base.lock' "$ROOT/merger_out.txt" || fail "forced attempt not logged"
(( LAST_REFRESH >= $(date -u +%s) - 1 && REFRESH_SKIPPED == 0 && REFRESH_FAILS == 0 )) || fail "counters not reset"
wait "$holder" || :; holder=""
echo "ok 3 forced refresh waits, then refreshes"

# 4. A failing fetch: base kept, no stamp, backoff doubles.
mkdir -p "$T/bin"
printf '#!/usr/bin/env bash\n[[ " $* " == *" fetch "* ]] && exit 1\nexec %s "$@"\n' "$(command -v git)" > "$T/bin/git"; chmod +x "$T/bin/git"
three=$(advance three); stamp_ago 130; before=$LAST_REFRESH; REFRESH_FAILS=1
if PATH="$T/bin:$PATH" dispatcher_refresh; then fail "failed fetch counted as a refresh"; fi
(( LAST_REFRESH == before && REFRESH_FAILS == 2 && REFRESH_RETRY_AT >= NOW + 59 )) || fail "failed fetch: stamp/backoff wrong"
[[ $(git -C "$ROOT/base" rev-parse HEAD) == "$two" ]] || fail "failed fetch moved base"
grep -q 'refresh: fetch of main failed (exit 1)' "$ROOT/merger_out.txt" || fail "failed fetch not logged"
echo "ok 4 failed fetch: base kept, not a read, backoff"

# 5. Lock files a killed fetch left behind: one older than 10 min (nested ref lock, shallow.lock) is removed after
#    a failed fetch and the next refresh works; a fresh one (a live writer's) is left alone.
mkdir -p "$ROOT/base/.git/refs/remotes/origin"
: > "$ROOT/base/.git/shallow.lock"; : > "$ROOT/base/.git/refs/remotes/origin/main.lock"
touch -d '-20 min' "$ROOT/base/.git/shallow.lock" "$ROOT/base/.git/refs/remotes/origin/main.lock"
: > "$ROOT/base/.git/packed-refs.lock"   # fresh
stamp_ago 130; REFRESH_FAILS=0
if dispatcher_refresh; then fail "fetch with stale locks counted as a refresh"; fi
[[ ! -e $ROOT/base/.git/shallow.lock && ! -e $ROOT/base/.git/refs/remotes/origin/main.lock ]] || fail "stale locks left behind"
[[ -e $ROOT/base/.git/packed-refs.lock ]] || fail "a fresh lock was removed"
grep -q 'refresh: removed a stale refs/remotes/origin/main.lock' "$ROOT/merger_out.txt" || fail "removal not logged"
rm -f "$ROOT/base/.git/packed-refs.lock"
stamp_ago 130; REFRESH_RETRY_AT=0
dispatcher_refresh || fail "refresh after stale locks failed"
[[ $(git -C "$ROOT/base" rev-parse HEAD) == "$three" ]] || fail "base not refreshed after stale locks"
echo "ok 5 stale lock files removed, fresh ones kept, next refresh works"

# 5b. A hung fetch gets TERM at its timeout (git removes its own locks then) and is bounded.
printf '#!/usr/bin/env bash\n[[ " $* " == *" fetch "* ]] && exec sleep 60\nexec %s "$@"\n' "$(command -v git)" > "$T/bin/git"
stamp_ago 130; t0=$SECONDS; REFRESH_FAILS=0
if PATH="$T/bin:$PATH" MERGER_REFRESH_FETCH_TIMEOUT=1 dispatcher_refresh; then fail "hung fetch counted as a refresh"; fi
(( SECONDS - t0 <= 5 )) || fail "hung fetch took $(( SECONDS - t0 ))s"
grep -q 'refresh: fetch of main failed (exit 124)' "$ROOT/merger_out.txt" || fail "hung fetch not logged"
echo "ok 5b hung fetch bounded"

# 6. Leading zeros are decimal.
stamp_ago 130; MERGER_REFRESH_FORCE=0900 dispatcher_refresh || fail "force 0900 refused"
! grep -q 'main not read for 130s' "$ROOT/merger_out.txt" || fail "0900 read as octal (forced at 130 s)"
echo "ok 6 decimal settings"

# 7. The backlog copy keeps base.lock exclusive (its disk use is not reserved against slot copies); new slot copies
#    wait while the refresh keeps finding the lock busy.
grep -q 'flock -w 300 7 && rm -rf "$B"' "$ROOT_REPO/tools/merger_loop.sh" || fail "backlog copy not exclusive"
grep -q '(( ! ${REFRESH_YIELD:-0} )) || return 1' "$ROOT_REPO/tools/merger_workers.sh" || fail "slot copies do not yield to a starved refresh"
echo "ok 7 backlog copy exclusive, slot copies yield"
# 8. Live confirmation of this exact main skips even a broken transport.
# A stale FETCH_HEAD, sibling ref, failed advertisement or moved tip cannot.
mkdir -p "$ROOT/base/tools"
stub="$ROOT/base/tools/verify_writer_head.py"
advertise() { printf "print('%s\\t%s')\n" "$1" "$2" > "$stub"; }
printf '%s\n' "$one" > "$ROOT/base/.git/FETCH_HEAD"
printf '#!/usr/bin/env bash\n[[ " $* " == *" fetch "* ]] && exit 1\nexec %s "$@"\n' "$(command -v git)" > "$T/bin/git"
advertise "$three" refs/heads/main
stamp_ago 130; PATH="$T/bin:$PATH" dispatcher_refresh || fail "unchanged main fetched"
[[ $(git -C "$ROOT/base" rev-parse HEAD) == "$three" ]] || fail "stale FETCH_HEAD used"
grep -q 'refresh: unchanged main confirmed' "$ROOT/merger_out.txt" || fail "reuse not logged"
for ref in refs/heads/main-old refs/heads/main; do
  mkdir -p "$ROOT/base/tools"; advertise "$three" "$ref"
  if [[ $ref == refs/heads/main ]]; then echo 'raise SystemExit(1)' >> "$stub"; fi
  stamp_ago 130
  if PATH="$T/bin:$PATH" dispatcher_refresh; then fail "invalid advertisement used"; fi
done
four=$(advance four); mkdir -p "$ROOT/base/tools"; advertise "$four" refs/heads/main
stamp_ago 130; dispatcher_refresh || fail "new tip not fetched"
[[ $(git -C "$ROOT/base" rev-parse HEAD) == "$four" ]] || fail "did not apply new tip"
echo "ok 8 unchanged main avoids fetch only on exact successful live confirmation"
echo "all passed"
