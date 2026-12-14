#!/usr/bin/env bash
# tools/taken_batches.sh: the batch job's shared list of open batches, read with git only (no GitHub API), for the desk.
# It fetches into a repository of its own (never into the merger's base checkout) and leaves nothing behind, even when
# its caller's timeout stops it.
set -euo pipefail
repo=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf -- "$T"' EXIT
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
export TMPDIR="$T/tmp"; mkdir -p "$TMPDIR"
git init -q --bare "$T/origin.git"
git -C "$T/origin.git" config uploadpack.allowAnySHA1InWant true
git init -q "$T/ws"; git -C "$T/ws" remote add origin "file://$T/origin.git"
git -C "$T/ws" commit -q --allow-empty -m base
list() {  # <at> <meta> : publishes refs/tags/oma-open-batches/list/<at> with queue, paths, meta
  local d="$T/l$1"; mkdir -p "$d"
  printf '7 alice 1795950000\n9 bob 1795950100\n' > "$d/queue"
  printf '7\tproofs/p-a.lean\n9\tstatements/p-b.lean\n' > "$d/paths"
  printf '%s' "$2" > "$d/meta"
  git -C "$d" init -q && git -C "$d" add -A && git -C "$d" commit -qm list &&
    git -C "$d" -c push.negotiate=false push -q "$T/origin.git" "HEAD:refs/tags/oma-open-batches/list/$1"
}
# the merger's checkout is only read: same refs, same objects, same config, and no temporary directory left behind
state() { git -C "$T/ws" for-each-ref; git -C "$T/ws" count-objects -v | grep -v '^size'; md5sum < "$T/ws/.git/config"; ls -A "$TMPDIR"; }
before=$(state)
untouched() { [[ $(state) == "$before" ]]; }
now=$(date +%s)
# none at all: exit 1, empty files
if bash "$repo/tools/taken_batches.sh" "$T/ws" "$T/out" 2>/dev/null; then exit 1; fi
[[ ! -s $T/out && ! -s $T/out.paths && ! -s $T/out.at ]]; untouched
# too old (3 hours): refused
list $(( now - 10800 )) "at $(( now - 10800 )) count 2"
if bash "$repo/tools/taken_batches.sh" "$T/ws" "$T/out" 2>/dev/null; then exit 1; fi
untouched
# a fresh one: read
list $(( now - 600 )) "at $(( now - 600 )) count 2"
bash "$repo/tools/taken_batches.sh" "$T/ws" "$T/out" 2>/dev/null
[[ $(cat "$T/out.at") == $(( now - 600 )) && $(wc -l < "$T/out") == 2 ]]
grep -qxF $'9\tstatements/p-b.lean' "$T/out.paths"
untouched
# the newest one fails its checks (meta does not match): refused, empty (the caller publishes without batch rows)
list $(( now - 60 )) "at 1 count 5"
if bash "$repo/tools/taken_batches.sh" "$T/ws" "$T/out" 2>/dev/null; then exit 1; fi
[[ ! -s $T/out && ! -s $T/out.paths && ! -s $T/out.at ]]; untouched
# one dated far ahead of this clock is ignored: the valid one before it is used
git -C "$T/origin.git" tag -d "oma-open-batches/list/$(( now - 60 ))" >/dev/null
list $(( now + 3600 )) "at $(( now + 3600 )) count 2"
bash "$repo/tools/taken_batches.sh" "$T/ws" "$T/out" 2>/dev/null
[[ $(cat "$T/out.at") == $(( now - 600 )) ]]; untouched
# the checkout's own auth header reaches the fetch by environment, never on a command line
git -C "$T/ws" config http.https://example.invalid/.extraheader "AUTHORIZATION: basic dGVzdA=="
mkdir -p "$T/spy"; real=$(command -v git)
cat > "$T/spy/git" <<EOF
#!/usr/bin/env bash
case " \$* " in *" ls-remote "*) { printf '%s\n' "\$*"; env | grep '^GIT_CONFIG_' | sort; } >> "$T/spy.log" ;; esac
exec "$real" "\$@"
EOF
chmod +x "$T/spy/git"; before=$(state)
PATH="$T/spy:$PATH" bash "$repo/tools/taken_batches.sh" "$T/ws" "$T/out" 2>/dev/null
k=$(sed -nE 's#^GIT_CONFIG_KEY_([0-9]+)=http\.https://example\.invalid/\.extraheader$#\1#p' "$T/spy.log" | head -1)
[[ -n $k ]] && grep -qx "GIT_CONFIG_VALUE_$k=AUTHORIZATION: basic dGVzdA==" "$T/spy.log"
grep -qx "GIT_CONFIG_COUNT=$(( k + 1 ))" "$T/spy.log"   # appended to any GIT_CONFIG_* the caller already had
! grep 'ls-remote' "$T/spy.log" | grep -q dGVzdA
untouched
# a fetch that hangs: the caller's timeout stops it at once, the git in flight with it, and nothing is left behind
cat > "$T/spy/git" <<EOF
#!/usr/bin/env bash
case " \$* " in *" fetch "*) echo \$\$ > "$T/hung.pid"; exec sleep 60 ;; esac
exec "$real" "\$@"
EOF
start=$(date +%s)
if PATH="$T/spy:$PATH" timeout 3 bash "$repo/tools/taken_batches.sh" "$T/ws" "$T/out" 2>/dev/null; then exit 1; fi
(( $(date +%s) - start < 15 ))
[[ ! -s $T/out && ! -s $T/out.paths && ! -s $T/out.at ]]
sleep 1; ! kill -0 "$(cat "$T/hung.pid")" 2>/dev/null   # the hung fetch was stopped too
untouched
echo 'taken_batches: missing, stale, fresh, failing, future, auth, timeout; base checkout untouched, nothing left behind.'
