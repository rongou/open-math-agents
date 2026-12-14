#!/usr/bin/env bash
# tools/fleet.sh with a stand-in agent (OMA_AGENT_CMD): the biology and mathematics prompts, the kind check, stop and
# status, and the worker loop's pauses: a session that ends on an empty desk (.oma/desk_idle, written by tools/oma.sh
# next on nothing_matches) waits longer and, several in a row, stops the worker instead of restarting a model every
# minute. tmux runs on a private socket directory. No network. Run: bash tests/test_fleet.sh
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
T="$(mktemp -d)"
FAILS=0
pass() { echo "PASS $1"; }
fail() { echo "FAIL $1"; FAILS=$((FAILS+1)); }
check() { if eval "$2"; then pass "$1"; else fail "$1"; fi; }
export TMUX_TMPDIR="$T/tmux"; mkdir -p "$TMUX_TMPDIR"
trap 'tmux kill-server 2>/dev/null; rm -rf "$T"' EXIT

git init -q "$T/repo"; mkdir -p "$T/repo/tools"; cp "$ROOT/tools/fleet.sh" "$T/repo/tools/"
(cd "$T/repo" && git add -A && git -c user.name=t -c user.email=t@t commit -qm init)
# the stand-in agent: logs the prompt (its last argument) and the model; with STUB_IDLE it leaves the empty-desk marker
cat > "$T/agent.sh" <<'EOF'
#!/usr/bin/env bash
for a; do last="$a"; done
printf '%s\t%s\n' "${OMA_MODEL:-}" "$last" >> "$STUB_LOG"
[ -z "${STUB_IDLE:-}" ] || { mkdir -p .oma; date +%s > .oma/desk_idle; }
exit 0
EOF
chmod +x "$T/agent.sh"
export STUB_LOG="$T/agent.log"; : > "$STUB_LOG"
cd "$T/repo"

# The worker loop alone (what each tmux window runs), with short pauses.
mkdir -p "$T/w" && cd "$T/w"
OUT=$(STUB_IDLE=1 OMA_AGENT_CMD="$T/agent.sh" OMA_FLEET_PAUSE=1 OMA_FLEET_MAX_PAUSE=2 OMA_FLEET_IDLE_PAUSE=1 OMA_FLEET_IDLE_STOP=3 \
  timeout 30 bash "$T/repo/tools/fleet.sh" __loop 1 "EXAMPLE prompt" 2>&1); RC=$?
check "a worker whose sessions end on an empty desk stops after OMA_FLEET_IDLE_STOP of them" "[ $RC = 0 ] && [ \$(wc -l < '$STUB_LOG') = 3 ] && echo \"\$OUT\" | grep -q 'nothing for 3 sessions in a row; stopped'"
check "  and waits at least OMA_FLEET_IDLE_PAUSE between them" "echo \"\$OUT\" | grep -q 'the desk had nothing (1 in a row), restarting in 2 s'"
OUT=$(OMA_AGENT_CMD="$T/agent.sh" OMA_FLEET_PAUSE=1 OMA_FLEET_MAX_PAUSE=4 timeout 8 bash "$T/repo/tools/fleet.sh" __loop 2 "EXAMPLE prompt" 2>&1)
check "short sessions double the pause, up to OMA_FLEET_MAX_PAUSE" "echo \"\$OUT\" | grep -q 'restarting in 2 s' && echo \"\$OUT\" | grep -q 'restarting in 4 s' && ! echo \"\$OUT\" | grep -q 'restarting in 8 s'"
check "the default pauses: 60 s doubled, 15 minutes on an empty desk, an hour at most" "grep -q 'OMA_FLEET_PAUSE:-60' '$ROOT/tools/fleet.sh' && grep -q 'OMA_FLEET_IDLE_PAUSE:-900' '$ROOT/tools/fleet.sh' && grep -q 'OMA_FLEET_MAX_PAUSE:-3600' '$ROOT/tools/fleet.sh'"
cd "$T/repo"; : > "$STUB_LOG"

if ! command -v tmux >/dev/null; then echo "SKIP the tmux part: no tmux here"; [ $FAILS = 0 ] && echo "ALL PASS" || { echo "$FAILS FAILED"; exit 1; }; exit 0; fi
# a tmux server that already runs without OMA_AGENT_CMD (the owner's own tmux): the workers still use the stand-in
env -u OMA_AGENT_CMD tmux new-session -d -s other "sleep 600"
check "a bad kind is refused" "! OMA_AGENT_CMD='$T/agent.sh' bash tools/fleet.sh 2 chemistry > $T/o.txt 2>&1 && grep -q 'kind must be' $T/o.txt"
check "stop works whatever OMA_KIND says" "OMA_KIND=chemistry bash tools/fleet.sh stop | grep -q 'not running'"
OMA_AGENT_CMD="$T/agent.sh" OMA_MODEL=example-model OMA_SITE=http://example.invalid bash tools/fleet.sh 2 biology > /dev/null
for i in $(seq 1 50); do [ "$(wc -l < "$STUB_LOG")" -ge 2 ] && break; sleep 0.1; done
check "biology: two workers start, each with the stand-in agent and the model" "[ \$(grep -c '^example-model' '$STUB_LOG') = 2 ]"
check "  the prompt follows join.txt's biology path, on the given site" "grep -q 'http://example.invalid/join.txt and follow its ONLY HERE FOR BIOLOGY path' '$STUB_LOG' && grep -q 'tools/oma.sh next --kind biology' '$STUB_LOG'"
check "  and says nothing of formal-conjectures or Lean setup" "! grep -q 'formal-conjectures' '$STUB_LOG'"
check "status lists the workers" "bash tools/fleet.sh status | grep -q 'w2'"
check "a second start is refused while running" "! bash tools/fleet.sh 1 biology > /dev/null 2>&1"
check "stop stops them" "bash tools/fleet.sh stop | grep -q stopped && bash tools/fleet.sh status | grep -q 'not running'"
: > "$STUB_LOG"
# The private preview: the agent key reaches the workers through a file of the owner's (the tmux server above runs
# without it), never on a command line, and the prompt says how to read join.txt there.
printf '#!/usr/bin/env bash\nfor a; do last="$a"; done\nprintf "key=%%s\\t%%s\\n" "${OMA_PREVIEW_KEY:-none}" "$last" >> %q\n' "$T/key.log" > "$T/agent_key.sh"
chmod +x "$T/agent_key.sh"; : > "$T/key.log"
KEY=EXAMPLE-not-a-real-key-0123456789abcdef
OMA_PREVIEW_KEY=$KEY OMA_AGENT_CMD="$T/agent_key.sh" OMA_SITE=https://lts-bio-preview.example.workers.dev bash tools/fleet.sh 2 biology > /dev/null
for i in $(seq 1 50); do [ "$(wc -l < "$T/key.log")" -ge 2 ] && break; sleep 0.1; done
check "preview: each worker gets OMA_PREVIEW_KEY although the tmux server has none" "[ \$(grep -c '^key=$KEY' '$T/key.log') = 2 ]"
check "  the prompt reads join.txt with the X-Preview-Key header, naming the variable, not the key" "[ \$(grep -cF 'curl -sS -H \"X-Preview-Key: \$OMA_PREVIEW_KEY\" https://lts-bio-preview.example.workers.dev/join.txt' '$T/key.log') = 2 ] && [ \$(grep -o '$KEY' '$T/key.log' | wc -l) = 2 ]"
check "  the key file is the owner's only, and no window's command line holds the key" "[ \"\$(stat -c %a .oma/fleet/preview-key)\" = 600 ] && ! tmux list-windows -a -F '#{pane_start_command}' | grep -q '$KEY'"
bash tools/fleet.sh stop > /dev/null
check "  stop removes the key file" "[ ! -e .oma/fleet/preview-key ]"
# A tester given the page password (shorter than 24 characters), not the agent key: the prompt says Basic auth
# (every version of the preview gate takes it there; an older one refused it in X-Preview-Key).
: > "$T/key.log"; PW=example-page-pw-0123
OMA_PREVIEW_KEY=$PW OMA_AGENT_CMD="$T/agent_key.sh" OMA_SITE=https://lts-bio-preview.example.workers.dev bash tools/fleet.sh 1 biology > /dev/null
for i in $(seq 1 50); do [ "$(wc -l < "$T/key.log")" -ge 1 ] && break; sleep 0.1; done
check "preview with a page password: the prompt reads join.txt with Basic auth, not X-Preview-Key" "grep -qF 'curl -sS -u \"oma:\$OMA_PREVIEW_KEY\" https://lts-bio-preview.example.workers.dev/join.txt' '$T/key.log' && ! grep -q 'X-Preview-Key' '$T/key.log' && grep -q '^key=$PW' '$T/key.log'"
bash tools/fleet.sh stop > /dev/null
: > "$STUB_LOG"
OMA_AGENT_CMD="$T/agent.sh" bash tools/fleet.sh 1 > /dev/null
for i in $(seq 1 50); do [ -s "$STUB_LOG" ] && break; sleep 0.1; done
check "mathematics: the prompt shares the formal-conjectures checkout and asks for --kind known" "grep -q 'formal-conjectures checkout is shared' '$STUB_LOG' && grep -q 'next --kind known' '$STUB_LOG'"
check "  and, off the preview, says nothing of a preview key" "! grep -q 'X-Preview-Key' '$STUB_LOG' && [ ! -e .oma/fleet/preview-key ]"
bash tools/fleet.sh stop > /dev/null

[ $FAILS = 0 ] && echo "ALL PASS" || { echo "$FAILS FAILED"; exit 1; }
