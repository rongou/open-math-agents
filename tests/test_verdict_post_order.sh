#!/usr/bin/env bash
# After waiting behind an earlier review of the same file (order "same"), a new file listed at the LIVE main is
# decided "already on main" at once (tools/verdict_one.sh, postorderonmain). Only an exact "file <path>" answer for
# the exact live commit counts; anything else takes the usual path. The contents read goes through the exported gh
# wrapper (the App token), never the gh binary on PATH.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
D=$(mktemp -d); trap 'rm -rf "$D"' EXIT
awk '/# Waited behind an earlier review of the same file/{f=1} f{print} f && /^        fi$/{exit}' "$root/tools/verdict_one.sh" > "$D/block.sh"
grep -q 'tick postorderonmain' "$D/block.sh"
live=$(printf '%040x' 42)
mkdir -p "$D/bin" "$D/ws/base/.github" "$D/slot/base/.github"
# the gh binary on PATH must never be used (it would spend the shared GITHUB_TOKEN)
printf '#!/bin/sh\necho BIN >> "%s/gh.log"; exit 1\n' "$D" > "$D/bin/gh"
# git: ls-remote of main answers $LS; anything else fails
printf '#!/bin/sh\necho "git $*" >> "%s/git.log"\n[ "$*" = "-C base ls-remote --refs --heads origin refs/heads/main" ] && [ -n "$LS" ] && printf "%%s\\trefs/heads/main\\n" "$LS"\n' "$D" > "$D/bin/git"
chmod +x "$D/bin/gh" "$D/bin/git"
post() {  # $1 FPATH; remaining args: VAR=value overrides. Prints EARLY_ON_MAIN, lint_main, ticket path, ticks.
  ( cd "$D/slot"; rm -f "$D/ticket.path" "$D/gh.log" "$D/git.log"; ticks=""
    PATH="$D/bin:$PATH"
    tick() { ticks+=" $1"; }
    gh() { echo "FN $*" >> "$D/gh.log"; [[ $2 == "repos/o/r/contents/${ENC:-$FPATH}?ref=$live" && -n $ANSWER ]] && printf '%s\n' "$ANSWER"; }
    export -f gh
    export FPATH=$1 D live; shift
    export LS=$live ANSWER="file $FPATH" ENC=""
    ORDER_RESULT=same OMA_ORDER_MODE=wait MODE=new WRITER_ADMISSION="" REPO=o/r OMA_ORDER_TICKET="$D/ticket" EARLY_ON_MAIN=0
    lint_main=old GITHUB_WORKSPACE="$D/ws"
    for kv in "$@"; do printf -v "${kv%%=*}" "%s" "${kv#*=}"; export "${kv%%=*}"; done
    source "$D/block.sh"
    printf '%s %s %s%s\n' "$EARLY_ON_MAIN" "$lint_main" "$(cat "$D/ticket.path" 2>/dev/null || echo -)" "$ticks" )
}
calls() { cat "$D/gh.log" 2>/dev/null | wc -l | tr -d ' '; }
[[ $(post proofs/on.lean) == "1 $live none postorderonmain" ]]; grep -q '^FN api repos/o/r/contents/proofs/on.lean' "$D/gh.log"; ! grep -q BIN "$D/gh.log"
[[ $(post "proofs/it's.lean" ENC="proofs/it%27s.lean") == "1 $live none postorderonmain" ]]
[[ $(post proofs/on.lean ANSWER=) == "0 old -" ]]                              # 404 / no answer
[[ $(post proofs/on.lean ANSWER="dir proofs/on.lean") == "0 old -" ]]          # not a file
[[ $(post proofs/on.lean ANSWER="file proofs/other.lean") == "0 old -" ]]      # another path
[[ $(post proofs/on.lean LS=) == "0 old -" ]] && [[ $(calls) == 0 ]]           # live main unreadable: no API call
[[ $(post proofs/on.lean LS=zz) == "0 old -" ]] && [[ $(calls) == 0 ]]         # not a sha
for skip in ORDER_RESULT=clear ORDER_RESULT=unknown OMA_ORDER_MODE=observe MODE=replace WRITER_ADMISSION=use MERGER_POST_ORDER_ON_MAIN=0; do
  [[ $(post proofs/on.lean "$skip") == "0 old -" ]] && [[ $(calls) == 0 && ! -s $D/git.log ]] || { echo "skip $skip"; exit 1; }
done
touch "$D/ws/budget_low"; [[ $(post proofs/on.lean) == "0 old -" && $(calls) == 0 ]]; rm "$D/ws/budget_low"
touch "$D/ws/writer-block-main"; [[ $(post proofs/on.lean OMA_DEDICATED_WRITER_STORE=1) == "0 old -" && $(calls) == 0 ]]; rm "$D/ws/writer-block-main"
# the control file is read from the runner's base, not the slot's checkout (refreshed only every 30-60 min)
echo " OFF" > "$D/ws/base/.github/merger-post-order-on-main"; echo on > "$D/slot/base/.github/merger-post-order-on-main"
[[ $(post proofs/on.lean) == "0 old -" && $(calls) == 0 ]]
echo on > "$D/ws/base/.github/merger-post-order-on-main"; echo off > "$D/slot/base/.github/merger-post-order-on-main"
[[ $(post proofs/on.lean) == "1 $live none postorderonmain" ]]
# placed after the merger_hold.txt check; decided early, the rest is the early-on-main path
v="$root/tools/verdict_one.sh"
awk '/held before merge/{h=NR} /# Waited behind an earlier review of the same file/{w=NR} END{exit !(h && w && h < w)}' "$v"
grep -q '^    if (( ! ${EARLY_ON_MAIN:-0} )) && \[\[ -n ${OMA_WRITER_TURN:-}' "$v"
grep -q '^      (( ! ${EARLY_ON_MAIN:-0} )) || GMRC=2$' "$v"
echo "test_verdict_post_order: ok"
