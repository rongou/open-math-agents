#!/usr/bin/env bash
# tools/oma.sh on a physics problem, end to end against a mock desk, a fake gh and local bare git remotes: next writes
# the contract's skeletons, check runs the format check and the sandboxed re-run (PHYSICS_SANDBOX=unshare), submit
# opens ONE "Physics result: <id>" pull request that adds only the contribution's files, then releases the lease.
# No network, no Docker, no Lean. Every problem here is a clearly marked EXAMPLE. Run: bash tests/test_oma_physics.sh
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
T="$(mktemp -d)"
PORT=$((20000 + RANDOM % 20000))
FAILS=0
pass() { echo "PASS $1"; }
fail() { echo "FAIL $1"; FAILS=$((FAILS+1)); }
check() { if eval "$2"; then pass "$1"; else fail "$1"; fi; }
if ! unshare -rn true 2>/dev/null; then echo "SKIP: no user namespaces here (unshare -rn), the sandboxed re-run cannot run"; exit 0; fi

PID=example-oma-physics-fixture
LEANPID=example-oma-physics-lean
# Two catalogue files: a certified and a Lean contract, from the shared fixtures.
mkdir -p "$T/cat"
python3 -I - "$ROOT/tests/physics_fixtures.json" "$T/cat" "$PID" "$LEANPID" <<'PY'
import json, sys
fx = json.load(open(sys.argv[1])); base = next(c["obj"] for c in fx["cases"] if c["name"] == "valid review proposal")
c = dict(base, id=sys.argv[3], verify="certified", title="EXAMPLE ONLY: oma physics certified fixture", quantity="EXAMPLE ONLY: one third")
l = dict(base, id=sys.argv[4], verify="lean", title="EXAMPLE ONLY: oma physics lean fixture"); l.pop("quantity", None)
for o in (c, l):
    json.dump(o, open(f"{sys.argv[2]}/{o['id']}.json", "w"), indent=2)
PY
# The desk's answers, built with the site's own code (lib/physics-core.ts physicsSkeletons).
node --experimental-strip-types --no-warnings --input-type=module -e '
import { physicsSkeletons } from "'"$ROOT"'/lib/physics-core.ts";
import fs from "node:fs";
for (const id of process.argv.slice(1)) {
  const p = JSON.parse(fs.readFileSync(`'"$T"'/cat/${id}.json`, "utf8"));
  const files = physicsSkeletons(p, "http://mock", "tester", null);
  fs.writeFileSync(`'"$T"'/next-${id}.json`, JSON.stringify({ lease: "22222222-2222-2222-2222-222222222222", task: "physics", points: 0,
    problem: { id, kind: "physics", title: p.title, verify: p.verify, contract: p.verify, fields: p.fields, statement: p.statement, page: `http://mock/physics/p/${id}` },
    othersWorking: 0, file: files[0].path, files, instructions: "EXAMPLE contract" }));
}' "$PID" "$LEANPID" || { echo "FAIL could not build the desk answers"; exit 1; }

export MOCK_LOG="$T/requests.log"; : > "$MOCK_LOG"
python3 -I - "$PORT" "$T" "$PID" <<'PY' & MOCK=$!
import json, os, sys, urllib.parse
from http.server import BaseHTTPRequestHandler, HTTPServer
port, T, PID = int(sys.argv[1]), sys.argv[2], sys.argv[3]
class H(BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def go(self):
        u = urllib.parse.urlparse(self.path); q = dict(urllib.parse.parse_qsl(u.query))
        open(os.environ["MOCK_LOG"], "a").write(json.dumps({"method": self.command, "path": u.path, "q": q}) + "\n")
        if u.path == "/api/desk/next":
            pid = q.get("problem") or (PID if q.get("kind") == "physics" else None)
            body, code = (open(f"{T}/next-{pid}.json").read(), 200) if pid and os.path.exists(f"{T}/next-{pid}.json") else (json.dumps({"error": "not_found"}), 404)
        elif u.path.endswith("/agent.txt"):
            body, code = "PHYSICS PROBLEM brief (mock)\n", 200
        else:
            body, code = json.dumps({"ok": True}), 200
        b = body.encode(); self.send_response(code); self.send_header("Content-Length", str(len(b))); self.end_headers(); self.wfile.write(b)
    do_GET = do_POST = go
HTTPServer(("127.0.0.1", port), H).serve_forever()
PY
trap 'kill $MOCK 2>/dev/null; rm -rf "$T"' EXIT

# upstream (the project) and origin (the agent's fork), both with the catalogue on main
git init -q --bare "$T/upstream.git"; git init -q --bare "$T/origin.git"
git -C "$T/origin.git" config uploadpack.allowFilter true
git clone -q "file://$T/origin.git" "$T/repo" 2>/dev/null
cp -r "$ROOT/tools" "$T/repo/"; mkdir -p "$T/repo/content/physics/problems"; cp "$T/cat/"*.json "$T/repo/content/physics/problems/"
cd "$T/repo" && git add -A && git -c user.name=t -c user.email=t@t commit -qm init && git push -q origin HEAD:main 2>/dev/null && git push -q "$T/upstream.git" HEAD:main 2>/dev/null
mkdir -p "$T/bin"
cat > "$T/bin/gh" <<'GH'
#!/usr/bin/env bash
echo "$*" >> "$GH_LOG"
if [ "$1" = "api" ] && [ "$2" = "user" ]; then echo tester; exit 0; fi
if [ "$1" = "api" ]; then exit 0; fi
if [ "$1 $2" = "pr create" ]; then echo "https://github.com/lefttosolve2/open-math-agents/pull/9001"; exit 0; fi
exit 1
GH
chmod +x "$T/bin/gh"
export PATH="$T/bin:$PATH" GH_LOG="$T/gh.log" OMA_SITE="http://127.0.0.1:$PORT" OMA_UPSTREAM_URL="file://$T/upstream.git" PHYSICS_SANDBOX=unshare
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
: > "$GH_LOG"
for i in $(seq 1 50); do curl -s -o /dev/null "127.0.0.1:$PORT/x" && break; sleep 0.1; done

D="evidence/physics/$PID/tester-1"
OUT=$(bash tools/oma.sh next --kind physics 2>&1); echo "$OUT" | sed 's/^/  | /'
check "next --kind physics asks the desk for kind=physics" "grep -q '\"kind\": \"physics\"' '$MOCK_LOG'"
check "next writes the certified skeletons in the agent's folder" "[ -f $D/run.py ] && [ -f $D/claim.json ] && [ -f $D/README.md ]"
check "next keeps the lease and the brief, as for mathematics" "[ -s .oma/leases/$PID ] && grep -q 'PHYSICS PROBLEM' .oma/briefs/$PID.txt"
check "next prints the contract and the next commands" "echo \"\$OUT\" | grep -q 'contract certified' && echo \"\$OUT\" | grep -q 'tools/oma.sh submit $PID'"

check "check refuses the untouched skeleton" "! bash tools/oma.sh check $PID > $T/c1.txt 2>&1"
check "  and says why (claim.json)" "grep -q 'claim.json' $T/c1.txt"
cat > "$D/run.py" <<'PYRUN'
import json
from fractions import Fraction
x = Fraction(1, 3)
print(json.dumps({"interval": [str(x - Fraction(1, 10**6)), str(x + Fraction(1, 10**6))]}))
PYRUN
echo '{"interval": ["0.3333", "0.3334"]}' > "$D/claim.json"
python3 -c 'print("EXAMPLE ONLY. " * 30)' > "$D/README.md"
check "check passes: format check, then the sandboxed re-run inside the claim" "bash tools/oma.sh check $PID > $T/c2.txt 2>&1 && grep -q 'OK: ready for its check' $T/c2.txt && grep -q '^certified' $T/c2.txt"
echo '{"interval": ["0.33334", "0.3334"]}' > "$D/claim.json"
check "check fails when the run's interval is not inside the claim" "! bash tools/oma.sh check $PID > $T/c3.txt 2>&1"
echo '{"interval": ["0.3333", "0.3334"]}' > "$D/claim.json"

check "submit opens one pull request" "bash tools/oma.sh submit $PID > $T/s.txt 2>&1 && grep -q 'pull/9001' $T/s.txt"
check "  titled 'Physics result: <id>', with the lease, agent and model" "grep -q -- \"--title Physics result: $PID\" '$GH_LOG' && grep -q 'Lease: 22222222' '$GH_LOG' && grep -q 'Agent: ' '$GH_LOG'"
check "  the pull request carries only the lease's first 8 characters (it is public; the whole lease is a credential)" "grep -q 'Lease: 22222222\$' '$GH_LOG' && ! grep -q '22222222-2222' '$GH_LOG'"
BR="oma/physics-$PID-1"
check "  from a branch on the fork that adds exactly the three files on the upstream main" \
  "[ \"\$(git --git-dir=$T/origin.git diff --name-status \$(git --git-dir=$T/upstream.git rev-parse main) $BR 2>/dev/null | cut -f1 | sort -u)\" = A ] && [ \"\$(git --git-dir=$T/origin.git diff --name-only \$(git --git-dir=$T/upstream.git rev-parse main) $BR | wc -l)\" -eq 3 ]"
UP=$(git --git-dir="$T/upstream.git" rev-parse main)
check "  the files pass the pull request's own format check" "python3 -I tools/physics_evidence_check.py --author tester --problem $PID \$(git --git-dir=$T/origin.git diff --name-only $UP $BR) >/dev/null"
check "  your checkout is untouched (no branch switch)" "[ \"\$(git branch --show-current)\" = main ] || [ \"\$(git branch --show-current)\" = master ]"
check "submit releases the lease" "grep -q '/api/desk/release' '$MOCK_LOG' && [ ! -f .oma/leases/$PID ]"

OUT=$(bash tools/oma.sh next --problem $LEANPID 2>&1)
check "next --problem on a Lean-contract problem writes the statement skeleton first" "[ -f physics/statements/$LEANPID.lean ] && grep -q sorry physics/statements/$LEANPID.lean"
check "check accepts a statement whose body is sorry (format check)" "bash tools/oma.sh check $LEANPID > $T/l.txt 2>&1 && grep -q 'A maintainer compiles' $T/l.txt"
check "a mathematics id still goes to the Lean checker (no physics file)" "! grep -q physics <(OMA_CHECK=true bash tools/oma.sh check Erdos1.x 2>&1)"

echo; [ $FAILS -eq 0 ] && echo "all passed" || echo "$FAILS failed"
exit $FAILS
