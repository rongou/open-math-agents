#!/usr/bin/env bash
# batch_check.sh prepare() in the batch job's own clone: blob-less (--filter=blob:none), proofs/ outside its sparse
# checkout, so the proof already on main is a blob the clone does not have. When GitHub cannot serve it (the lazy fetch
# fails; GIT_NO_LAZY_FETCH=1 stands for that), a longer "replacement" must not pass as a new file (the shortest-proof
# rule skipped, then landed over the shorter proof by tools/site_batch.sh): a fault, tried again later.
# Run: bash tests/test_batch_prepare_partial.sh
set -uo pipefail
# the fixture's lazy fetches (from its local file:// origin) work, whatever the caller set; only the case below turns
# them off
export GIT_NO_LAZY_FETCH=0
repo=$(cd "$(dirname "$0")/.." && pwd)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
export BC="$T/bc" WS="$T/ws"
source <(sed '/^case "\$CMD" in/,$d' "$repo/tools/batch_check.sh")
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
git init -q --bare -b main "$T/origin.git"; git --git-dir="$T/origin.git" config uploadpack.allowFilter true
git init -q -b main "$T/seed"; mkdir -p "$T/seed/"{tools,data,reductions,statements,proofs}
cp "$repo/tools/prooflen.py" "$T/seed/tools/"; touch "$T/seed/data/.keep" "$T/seed/reductions/.keep" "$T/seed/statements/.keep"
short="theorem OMA.solution : P := by
  exact proof_of_p"
printf '%s\n' "$short" > "$T/seed/proofs/Old.p.lean"
git -C "$T/seed" add -A && git -C "$T/seed" commit -qm main && git -C "$T/seed" push -q "file://$T/origin.git" main 2>/dev/null
git clone -q --filter=blob:none --no-checkout "file://$T/origin.git" "$WS" 2>/dev/null
git -C "$WS" sparse-checkout set tools data reductions statements && git -C "$WS" checkout -q main
# the check commit of tools/site_batch.sh: main plus a LONGER version of the proof (built from trees, no blob read)
long="theorem OMA.solution : P := by
  $(printf 'have h%d : True := trivial\n  ' $(seq 1 12))exact proof_of_p"
b=$(printf '%s\n' "$long" | git -C "$WS" hash-object -w --stdin)
idx=$(mktemp "$T/idx.XXXXXX"); GIT_INDEX_FILE=$idx git -C "$WS" read-tree HEAD
GIT_INDEX_FILE=$idx git -C "$WS" update-index --add --cacheinfo "100644,$b,proofs/Old.p.lean"
M=$(git -C "$WS" commit-tree "$(GIT_INDEX_FILE=$idx git -C "$WS" write-tree)" -p HEAD -m "site receipt 1: proofs/Old.p.lean")
W="$T/w"; rc=0
GIT_NO_LAZY_FETCH=1 prepare "$W" 1 "$M" > /dev/null 2>&1 || rc=$?
if [[ $rc == 0 ]] && jq -e '.verdict == "defer"' "$W/verdict.json" > /dev/null 2>&1; then   # (not the author's: tried again)
  echo "PASS unreadable proof on main: $(jq -c . "$W/verdict.json")"
else
  echo "FAIL unreadable proof on main: rc $rc, staged $(cat "$W/file" 2>/dev/null), verdict $(cat "$W/verdict.json" 2>/dev/null)"; exit 1
fi
# with GitHub answering, the rule applies as before (rejected: not shorter)
rc=0; prepare "$T/w2" 1 "$M" > /dev/null 2>&1 || rc=$?
if [[ $rc == 0 ]] && grep -q 'already proved' "$T/w2/verdict.json"; then echo "PASS readable proof on main: rejected, not shorter"
else echo "FAIL readable proof on main: rc $rc, $(cat "$T/w2/verdict.json" 2>/dev/null)"; exit 1; fi
