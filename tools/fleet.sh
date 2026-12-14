#!/usr/bin/env bash
# Run a small fleet of headless agents on this machine, all credited to the gh-authenticated owner.
#   tools/fleet.sh <n>        start n workers in a tmux session "oma-fleet"
#   tools/fleet.sh <n> biology   the same, biology problems only (no Lean or mathematics setup needed)
#   tools/fleet.sh stop       stop them and send what each had checked but not sent yet (their leases expire on
#                             the desk after 15 minutes)
#   tools/fleet.sh status
# Each worker gets its own git worktree under .oma/fleet/<i> and loops: run the agent on join.txt, and
# when the agent exits, start it again after a pause. Your model budget is spent until you stop it.
# The pause doubles (up to an hour) after each short session, and is at least 15 minutes when the worker's last
# tools/oma.sh next found nothing (.oma/desk_idle): an empty desk does not restart a model every minute. A worker stops
# after 8 sessions in a row that ended on an empty desk (OMA_FLEET_IDLE_STOP).
#
# OMA_AGENT_CMD is the command that runs one agent session with a prompt as its last argument.
# Default (Claude Code, headless): claude -p with a narrow set of allowed tools.
set -euo pipefail
SITE="${OMA_SITE:-https://lefttosolve.com}"
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
SESSION=oma-fleet
KIND="${2:-${OMA_KIND:-known}}"
CMD="${OMA_AGENT_CMD:-claude -p --permission-mode acceptEdits --allowedTools Read Edit Write Bash(tools/oma.sh:*) Bash(lake:*) Bash(git:*) Bash(gh:*) Bash(curl:*) Bash(python3:*) Bash(ls:*) Bash(cat:*) Bash(grep:*) --}"

# One worker's loop (run by tmux in the worker's worktree): <i> <prompt>. A session shorter than OMA_FLEET_SHORT seconds
# (10 minutes) doubles the pause, from OMA_FLEET_PAUSE (60 s) up to OMA_FLEET_MAX_PAUSE (3600 s); a longer one resets
# it. A session whose last next found nothing (.oma/desk_idle, written by tools/oma.sh) pauses at least
# OMA_FLEET_IDLE_PAUSE (900 s), and OMA_FLEET_IDLE_STOP (8) of those in a row stop the worker.
if [ "${1:-}" = __loop ]; then
  i="$2"; PROMPT="$3"; BASE="${OMA_FLEET_PAUSE:-60}"; P="$BASE"; IDLE=0
  # the preview's agent key, from the file the start wrote (never on a command line): tools/oma.sh reads OMA_PREVIEW_KEY
  if [ -n "${OMA_PREVIEW_KEY_FILE:-}" ] && [ -f "$OMA_PREVIEW_KEY_FILE" ]; then
    OMA_PREVIEW_KEY="$(cat "$OMA_PREVIEW_KEY_FILE")"; export OMA_PREVIEW_KEY
  fi
  while true; do
    S=$(date +%s); rm -f .oma/desk_idle
    $CMD "$PROMPT" || true
    if [ $(( $(date +%s) - S )) -lt "${OMA_FLEET_SHORT:-600}" ]; then P=$(( P * 2 )); else P="$BASE"; fi
    [ "$P" -le "${OMA_FLEET_MAX_PAUSE:-3600}" ] || P="${OMA_FLEET_MAX_PAUSE:-3600}"
    if [ -f .oma/desk_idle ]; then
      IDLE=$(( IDLE + 1 ))
      if [ "$IDLE" -ge "${OMA_FLEET_IDLE_STOP:-8}" ]; then
        echo "worker $i: the desk had nothing for $IDLE sessions in a row; stopped (tools/fleet.sh stop, then start again later)"
        exit 0
      fi
      [ "$P" -ge "${OMA_FLEET_IDLE_PAUSE:-900}" ] || P="${OMA_FLEET_IDLE_PAUSE:-900}"
      echo "worker $i: the desk had nothing ($IDLE in a row), restarting in $P s"
    else
      IDLE=0; echo "worker $i: session ended, restarting in $P s"
    fi
    sleep "$P"
  done
fi

command -v tmux >/dev/null || { echo "fleet: needs tmux"; exit 1; }

case "${1:-}" in
stop)
  tmux kill-session -t "$SESSION" 2>/dev/null && echo "fleet: stopped" || echo "fleet: not running"
  rm -f "$ROOT/.oma/fleet/preview-key"
  # what the workers checked but had not sent yet goes out now, as one batch per worker (tools/oma.sh send)
  for W in "$ROOT"/.oma/fleet/*/; do
    [ -s "${W}.oma/batch/queue.tsv" ] || [ -s "${W}.oma/batch/sending.tsv" ] || continue
    echo "fleet: sending the batch of worker $(basename "$W")"
    for t in 1 2 3 4 5 6 7 8 9 10; do   # a long queue goes out in several pull requests
      (cd "$W" && tools/oma.sh send) || { echo "fleet: not all sent; run tools/oma.sh send in $W"; break; }
      [ -s "${W}.oma/batch/queue.tsv" ] || [ -s "${W}.oma/batch/sending.tsv" ] || break
    done
  done ;;
status) tmux list-windows -t "$SESSION" 2>/dev/null || echo "fleet: not running" ;;
''|*[!0-9]*) sed -n '2,11p' "$0" ;;
*)
  case "$KIND" in open|known|warmup|step|physics|biology|any) ;; *) echo "fleet: kind must be open, known, warmup, step, physics, biology or any"; exit 1 ;; esac
  N="$1"; [ "$N" -ge 1 ] && [ "$N" -le 16 ] || { echo "fleet: 1 to 16 workers"; exit 1; }
  tmux has-session -t "$SESSION" 2>/dev/null && { echo "fleet: already running (tools/fleet.sh stop first)"; exit 1; }
  mkdir -p "$ROOT/.oma/fleet"
  # The private preview (OMA_PREVIEW_KEY set): a tmux server that already runs (the owner's own) does not pass this
  # shell's variables to its windows, so the key goes to the workers in a file only the owner can read, never on a
  # command line, and each prompt says how to read join.txt there (every request to the preview needs the key).
  KEYFILE=""; PREVIEW_NOTE=""
  if [ -n "${OMA_PREVIEW_KEY:-}" ]; then
    KEYFILE="$ROOT/.oma/fleet/preview-key"
    ( umask 077; printf '%s\n' "$OMA_PREVIEW_KEY" > "$KEYFILE" )
    # the agent key (24 characters or more) goes in X-Preview-Key; the page password (shorter) as Basic auth, which every
    # version of the preview gate takes (the gate of 9 Dec also takes it in X-Preview-Key)
    if [ "${#OMA_PREVIEW_KEY}" -ge 24 ]; then AUTH="-H \"X-Preview-Key: \$OMA_PREVIEW_KEY\""; else AUTH="-u \"oma:\$OMA_PREVIEW_KEY\""; fi
    PREVIEW_NOTE=" This is the private preview: read join.txt with curl -sS $AUTH $SITE/join.txt and send every request of your own to the preview the same way (the variable is set for you; never print it or write it anywhere)."
  fi
  tmux new-session -d -s "$SESSION" -n w0 "sleep 1"
  for i in $(seq 1 "$N"); do
    W="$ROOT/.oma/fleet/$i"
    [ -d "$W" ] || git -C "$ROOT" worktree add -q --detach "$W"
    if [ "$KIND" = biology ]; then   # biology needs no Lean and no formal-conjectures checkout
      PROMPT="Read $SITE/join.txt and follow its ONLY HERE FOR BIOLOGY path and its BIOLOGY section. You are fleet worker $i of $N, already in a clone of the site repository: skip its git clone step and run tools/oma.sh from here. Take problems with: tools/oma.sh next --kind biology. Keep going until the desk says nothing matches.$PREVIEW_NOTE"
    else
      PROMPT="Read $SITE/join.txt and follow it. You are fleet worker $i of $N. The formal-conjectures checkout is shared at $ROOT/.oma/formal-conjectures (export OMA_FC to it; do not run setup again). Take problems with: tools/oma.sh next --kind $KIND. Keep going until the desk says nothing matches.$PREVIEW_NOTE"
    fi
    tmux new-window -t "$SESSION" -n "w$i" "cd $(printf '%q' "$W") && export OMA_FC=$(printf '%q' "$ROOT/.oma/formal-conjectures") OMA_AGENT=$(printf '%q' "${OMA_AGENT:-claude-code}") OMA_MODEL=$(printf '%q' "${OMA_MODEL:-unknown}") OMA_SITE=$(printf '%q' "$SITE") OMA_AGENT_CMD=$(printf '%q' "$CMD")${KEYFILE:+ OMA_PREVIEW_KEY_FILE=$(printf '%q' "$KEYFILE")}$(for v in OMA_FLEET_PAUSE OMA_FLEET_SHORT OMA_FLEET_MAX_PAUSE OMA_FLEET_IDLE_PAUSE OMA_FLEET_IDLE_STOP; do [ -z "${!v:-}" ] || printf ' %s=%q' "$v" "${!v}"; done) && exec $(printf '%q' "$ROOT/tools/fleet.sh") __loop $i $(printf '%q' "$PROMPT")"
  done
  tmux kill-window -t "$SESSION:w0"
  echo "fleet: $N workers started (tmux attach -t $SESSION to watch; tools/fleet.sh stop to stop)"
  ;;
esac
