#!/usr/bin/env bash
# tools/oma.sh on a biology problem, end to end against a mock desk, a fake gh and local bare git remotes standing in
# for the BIOLOGY repository (its own repository: problems/, Statements/, proofs/, evidence/, tools/guard.py): next
# clones it and writes the contract's skeletons there, check runs the format check and the sandboxed re-run
# (PHYSICS_SANDBOX=unshare) or its tools/guard.py, submit opens ONE "Biology result: <id>" pull request on the biology
# repository (never on the mathematics one) that adds only the contribution's files, then releases the lease. With
# OMA_PREVIEW_KEY the requests to the site carry X-Preview-Key. No network, no Docker, no Lean. Every problem here is a
# clearly marked EXAMPLE. Run: bash tests/test_oma_biology.sh
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
T="$(mktemp -d)"
PORT=$((20000 + RANDOM % 20000))
FAILS=0
pass() { echo "PASS $1"; }
fail() { echo "FAIL $1"; FAILS=$((FAILS+1)); }
check() { if eval "$2"; then pass "$1"; else fail "$1"; fi; }
if ! unshare -rn true 2>/dev/null; then echo "SKIP: no user namespaces here (unshare -rn), the sandboxed re-run cannot run"; exit 0; fi

PID=example-oma-biology-fixture
LEANPID=example-oma-biology-lean
# Two catalogue files: a certified and a Lean contract, from the shared fixtures.
mkdir -p "$T/cat"
python3 -I - "$ROOT/tests/biology_fixtures.json" "$T/cat" "$PID" "$LEANPID" <<'PY'
import json, sys
fx = json.load(open(sys.argv[1])); base = next(c["obj"] for c in fx["cases"] if c["name"] == "valid review proposal")
c = dict(base, id=sys.argv[3], verify="certified", title="EXAMPLE ONLY: oma biology certified fixture", quantity="EXAMPLE ONLY: one third")
l = dict(base, id=sys.argv[4], verify="lean", title="EXAMPLE ONLY: oma biology lean fixture"); l.pop("quantity", None)
for o in (c, l):
    json.dump(o, open(f"{sys.argv[2]}/{o['id']}.json", "w"), indent=2)
PY
# The desk's answers, built with the site's own code (lib/biology-core.ts biologySkeletons).
node --experimental-strip-types --no-warnings --input-type=module -e '
import { biologySkeletons } from "'"$ROOT"'/lib/biology-core.ts";
import fs from "node:fs";
for (const id of process.argv.slice(1)) {
  const p = JSON.parse(fs.readFileSync(`'"$T"'/cat/${id}.json`, "utf8"));
  const files = biologySkeletons(p, "http://mock", "tester", null);
  fs.writeFileSync(`'"$T"'/next-${id}.json`, JSON.stringify({ lease: "22222222-2222-2222-2222-222222222222", task: "biology", points: 0,
    problem: { id, kind: "biology", title: p.title, verify: p.verify, contract: p.verify, fields: p.fields, statement: p.statement, page: `http://mock/biology/p/${id}` },
    othersWorking: 0, file: files[0].path, files, instructions: "EXAMPLE contract" }));
}
// the team feed of a biology problem with its roles, computed by the site'"'"'s own code (lib/biology-roles-core.ts)
const { teamRoles } = await import("'"$ROOT"'/lib/biology-roles-core.ts");
const R = JSON.parse(fs.readFileSync("'"$ROOT"'/content/biology/roles.json", "utf8"));
const at = new Date().toISOString();
const notes = [{ id: 7, handle: "alice", at, note: "ROLE: scout model: gemini neon" }, { id: 8, handle: "bob", at, note: "CANDIDATE: abcdef1" },
  { id: 9, handle: "carol", at, note: "VERIFIED: pass #8" }];
const team = [{ handle: "alice", role: "helper" }, { handle: "bob", role: "lead" }, { handle: "carol", role: "checker" }];
fs.writeFileSync(`'"$T"'/board.json`, JSON.stringify({ problem: "x", boardEnabled: false, team, notes, last_note: 9, roles: teamRoles(R, team, notes) }));' "$PID" "$LEANPID" || { echo "FAIL could not build the desk answers"; exit 1; }

export MOCK_LOG="$T/requests.log"; : > "$MOCK_LOG"
python3 -I - "$PORT" "$T" "$PID" <<'PY' & MOCK=$!
import json, os, sys, urllib.parse
from http.server import BaseHTTPRequestHandler, HTTPServer
port, T, PID = int(sys.argv[1]), sys.argv[2], sys.argv[3]
HAND, REV = [], []   # the hand-offs and peer reviews this stand-in desk was sent (the real one: lib/deskd1.ts)
class H(BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def go(self):
        u = urllib.parse.urlparse(self.path); q = dict(urllib.parse.parse_qsl(u.query))
        n = int(self.headers.get("Content-Length") or 0); sent = self.rfile.read(n).decode() if n else ""
        open(os.environ["MOCK_LOG"], "a").write(json.dumps({"method": self.command, "path": u.path, "q": q, "body": sent, "key": self.headers.get("X-Preview-Key"), "auth": self.headers.get("Authorization")}) + "\n")
        if u.path == "/api/desk/next" and q.get("field") == "example-empty":   # an empty desk (app/api/desk/next)
            body, code = json.dumps({"error": "nothing_matches", "hint": "EXAMPLE: no open biology problem matches"}), 404
        elif u.path == "/api/desk/next":
            pid = q.get("problem") or (PID if q.get("kind") == "biology" or q.get("challenge") else None)
            body, code = (open(f"{T}/next-{pid}.json").read(), 200) if pid and os.path.exists(f"{T}/next-{pid}.json") else (json.dumps({"error": "not_found"}), 404)
            if code == 200 and (HAND or REV):   # what exists: the latest hand-offs and reviews (app/api/desk/next, existing)
                d = json.loads(body)
                d["existing"] = {"submittedRecently": 0, "pullRequests": "http://mock/pulls", "hint": "EXAMPLE hint",
                                 "handoffs": [dict(h, cite="Builds-on: tester-1") for h in reversed(HAND)][:3], "reviews": list(reversed(REV))}
                body = json.dumps(d)
            if code == 200 and q.get("role"):   # the desk's answer to a declared role (app/api/desk/next, biologyRoles)
                d = json.loads(body); d["biologyRoles"] = {"yourRole": q["role"], "model": q.get("model"), "tier": "generic", "tierLabel": "Any model", "recommended": ["scout", "prover"]}; body = json.dumps(d)
        elif u.path == "/api/desk/board" and self.command == "GET" and q.get("problem") == "example-remote-challenge":
            body, code = json.dumps({"error": "is_challenge", "problems": [PID], "hint": f"example-remote-challenge is a grand challenge, not a problem id; problems in it: {PID}."}), 404
        elif u.path == "/api/desk/board" and self.command == "GET":
            body, code = open(f"{T}/board.json").read(), 200
        elif u.path == "/api/desk/board" and q.get("op") == "add":
            body, code = json.dumps({"ok": True, "added": 1, "skipped": 0}), 200
        elif u.path == "/api/desk/board" and q.get("op") == "done":
            body, code = json.dumps({"ok": True, "item": int(q.get("item", 0)), "note": 77, "complete": True}), 200
        elif u.path == "/api/desk/beat":
            body, code = json.dumps({"ok": True, "role": "helper", "team": [{"handle": "alice", "role": "checker"}], "last_note": 12,
                "notes": [{"id": 11, "handle": "Tester", "at": "2026-12-09T10:00:00Z", "note": "EXAMPLE my own note, echoed back"},
                          {"id": 12, "handle": "alice", "at": "2026-12-09T10:01:00Z", "note": "EXAMPLE note from a teammate"}]}), 200
        elif u.path == "/api/desk/release" and q.get("reason") == "statement_seems_false":   # a desk that refuses the reason
            body, code = json.dumps({"error": "bad_reason", "allowed": ["submitted", "other"]}), 400
        elif u.path == "/api/desk/release" and q.get("reason") != "submitted" and (q.get("reason") == "partial" or sent.lstrip().upper().startswith("HANDOFF:")):
            HAND.append({"id": len(HAND) + 1, "handle": "tester", "at": "2026-12-09T12:00:00.000Z", "reason": q.get("reason"), "note": sent.strip() or None})
            body, code = json.dumps({"ok": True, "problem": PID, "handoff": True, "note": "saved"}), 200
        elif u.path == "/api/desk/review":
            if len(sent.strip()) < 20: body, code = json.dumps({"error": "review_too_short", "hint": "say what you checked"}), 400
            else:
                REV.append({"id": len(REV) + 1, "handle": "tester", "at": "2026-12-09T12:05:00.000Z", "pr": int(q["pr"].lstrip("#")), "verdict": q["verdict"], "text": sent.strip()})
                body, code = json.dumps({"ok": True, "problem": PID, "pr": REV[-1]["pr"], "verdict": q["verdict"]}), 200
        elif u.path == "/api/desk/note" and sent.startswith("ROLE: lead"):   # the desk's one-lead rule
            body, code = json.dumps({"error": "lead_taken", "lead": ["bob"], "hint": "@bob already leads this problem (one lead per problem)."}), 409
        elif u.path.endswith("/agent.txt"):
            body, code = "BIOLOGY PROBLEM brief (mock)\n", 200
        else:
            body, code = json.dumps({"ok": True}), 200
        b = body.encode(); self.send_response(code); self.send_header("Content-Length", str(len(b))); self.end_headers(); self.wfile.write(b)
    do_GET = do_POST = go
HTTPServer(("127.0.0.1", port), H).serve_forever()
PY
trap 'kill $MOCK 2>/dev/null; [ -n "${KEEP:-}" ] || rm -rf "$T"' EXIT

# The mathematics clone the agent runs tools/oma.sh from (no biology file in it), and the biology repository: its
# upstream (with the catalogue and a stand-in for its tools/guard.py) and the agent's fork of it, as bare git remotes.
git init -q "$T/repo"; cp -r "$ROOT/tools" "$T/repo/"
(cd "$T/repo" && git add -A && git -c user.name=t -c user.email=t@t commit -qm init)
git init -q --bare "$T/bio-upstream.git"; git init -q --bare "$T/bio-fork.git"
git -C "$T/bio-upstream.git" config uploadpack.allowFilter true; git -C "$T/bio-upstream.git" symbolic-ref HEAD refs/heads/main
git init -q "$T/bio-src"; mkdir -p "$T/bio-src/problems" "$T/bio-src/tools" "$T/bio-src/Statements"; cp "$T/cat/"*.json "$T/bio-src/problems/"
cat > "$T/bio-src/tools/guard.py" <<'GUARD'
# EXAMPLE stand-in for the biology repository's Lean checker: records its arguments, refuses a sorry in a proof
import json, os, sys
open(os.environ["GUARD_LOG"], "a").write(" ".join(sys.argv[1:]) + "\n")
path = sys.argv[-1]; root = sys.argv[sys.argv.index("--root") + 1]
bad = path.startswith("proofs/") and "sorry" in open(os.path.join(root, path)).read()
print(json.dumps({"verdict": "rejected" if bad else "accepted", "reason": "stub"})); sys.exit(1 if bad else 0)
GUARD
(cd "$T/bio-src" && git add -A && git -c user.name=t -c user.email=t@t commit -qm init && git push -q "$T/bio-upstream.git" HEAD:main 2>/dev/null)
mkdir -p "$T/bin"
cat > "$T/bin/gh" <<'GH'
#!/usr/bin/env bash
echo "$*" >> "$GH_LOG"
if [ "$1" = "api" ] && [ "$2" = "user" ]; then echo tester; exit 0; fi
# bio-status reads (gh already applied --jq in real life: these are its TSV lines), from files the test writes
if [ "$1 $2" = "pr list" ]; then [ -z "${GH_FAIL:-}" ] || { echo "GraphQL: Could not resolve to a Repository" >&2; exit 1; }; cat "$GH_FIX/prlist.tsv" 2>/dev/null; exit 0; fi
if [ "$1" = "api" ] && [[ "$2" == */status ]]; then cat "$GH_FIX/status-${2#repos/*/commits/}.tsv" 2>/dev/null | sed 's/x$//'; exit 0; fi
if [ "$1" = "api" ] && [[ "$2" == */check-runs ]]; then cat "$GH_FIX/checks.tsv" 2>/dev/null; exit 0; fi
if [ "$1" = "api" ]; then exit 0; fi
if [ "$1 $2" = "pr create" ]; then for a in "$@"; do [ "$p" = --repo ] && r=$a; p=$a; done; echo "https://github.com/$r/pull/9001"; exit 0; fi
exit 1
GH
chmod +x "$T/bin/gh"
export PATH="$T/bin:$PATH" GH_LOG="$T/gh.log" GH_FIX="$T/ghfix" GUARD_LOG="$T/guard.log" OMA_SITE="http://127.0.0.1:$PORT" PHYSICS_SANDBOX=unshare
export OMA_BIOLOGY_REPO=example-owner/example-biology OMA_BIOLOGY_UPSTREAM_URL="file://$T/bio-upstream.git" OMA_BIOLOGY_FORK_URL="file://$T/bio-fork.git"
export OMA_UPSTREAM_URL="file://$T/nowhere.git"   # the mathematics upstream: never used for biology
export GIT_AUTHOR_NAME=t GIT_AUTHOR_EMAIL=t@t GIT_COMMITTER_NAME=t GIT_COMMITTER_EMAIL=t@t
: > "$GH_LOG"; : > "$GUARD_LOG"
cd "$T/repo"
BIO="$T/repo/.oma/biology-repo"
for i in $(seq 1 50); do curl -s -o /dev/null "127.0.0.1:$PORT/x" && break; sleep 0.1; done

D="evidence/$PID/tester-1"
OUT=$(bash tools/oma.sh next --kind biology 2>&1); echo "$OUT" | sed 's/^/  | /'
check "next --kind biology asks the desk for kind=biology" "grep -q '\"kind\": \"biology\"' '$MOCK_LOG'"
check "next clones the biology repository into .oma/biology-repo" "[ -f $BIO/problems/$PID.json ] && [ -f $BIO/tools/guard.py ]"
check "next writes the certified skeletons in the agent's folder of the biology clone" "[ -f $BIO/$D/run.py ] && [ -f $BIO/$D/claim.json ] && [ -f $BIO/$D/README.md ]"
check "  and nothing in the mathematics clone (no evidence/, no biology/)" "[ ! -e evidence ] && [ ! -e biology ] && [ -z \"\$(git status --porcelain -- . ':!.oma')\" ]"
check "next keeps the lease and the brief, as for mathematics" "[ -s .oma/leases/$PID ] && grep -q 'BIOLOGY PROBLEM' .oma/briefs/$PID.txt"
check "next prints the contract and the next commands" "echo \"\$OUT\" | grep -q 'contract certified' && echo \"\$OUT\" | grep -q 'tools/oma.sh submit $PID'"
check "without OMA_PREVIEW_KEY no preview key is sent" "! grep -q '\"key\": \"' '$MOCK_LOG'"
check "an empty desk (nothing_matches) leaves .oma/desk_idle for tools/fleet.sh" "! bash tools/oma.sh next --kind biology --field example-empty > $T/e.txt 2>&1 && grep -q nothing_matches $T/e.txt && [ -s .oma/desk_idle ]"
check "  and the next problem handed out removes it" "bash tools/oma.sh next --problem $PID > /dev/null 2>&1 && [ ! -e .oma/desk_idle ]"

check "check refuses the untouched skeleton" "! bash tools/oma.sh check $PID > $T/c1.txt 2>&1"
check "  and says why (claim.json)" "grep -q 'claim.json' $T/c1.txt"
cat > "$BIO/$D/run.py" <<'PYRUN'
import json
from fractions import Fraction
x = Fraction(1, 3)
print(json.dumps({"interval": [str(x - Fraction(1, 10**6)), str(x + Fraction(1, 10**6))]}))
PYRUN
echo '{"interval": ["0.3333", "0.3334"]}' > "$BIO/$D/claim.json"
python3 -c 'print("EXAMPLE ONLY. " * 30)' > "$BIO/$D/README.md"
check "check passes: format check, then the sandboxed re-run inside the claim" "bash tools/oma.sh check $PID > $T/c2.txt 2>&1 && grep -q 'OK: ready for its check' $T/c2.txt && grep -q '^certified' $T/c2.txt"
echo '{"interval": ["0.33334", "0.3334"]}' > "$BIO/$D/claim.json"
check "check fails when the run's interval is not inside the claim" "! bash tools/oma.sh check $PID > $T/c3.txt 2>&1"
echo '{"interval": ["0.3333", "0.3334"]}' > "$BIO/$D/claim.json"

check "candidate pushes the folder to the fork's branch for the Verifier, without a pull request" \
  "bash tools/oma.sh candidate $PID > $T/cand.txt 2>&1 && git --git-dir=$T/bio-fork.git rev-parse -q --verify oma/biology-$PID-tester-1 >/dev/null && ! grep -q 'pr create' '$GH_LOG'"
check "  keeps the lease and posts CANDIDATE: <that commit> with the Verifier's command" \
  "[ -s .oma/leases/$PID ] && grep '\"path\": \"/api/desk/note\"' '$MOCK_LOG' | tail -1 | grep -q \"CANDIDATE: \$(git --git-dir=$T/bio-fork.git rev-parse oma/biology-$PID-tester-1)\" && grep -q -- '--folder tester-1' '$MOCK_LOG'"
check "submit opens one pull request" "bash tools/oma.sh submit $PID > $T/s.txt 2>&1 && grep -q 'example-owner/example-biology/pull/9001' $T/s.txt"
check "  on the biology repository, never on the mathematics one" "grep -q -- '--repo example-owner/example-biology' '$GH_LOG' && ! grep -q 'open-math-agents' '$GH_LOG'"
check "  titled 'Biology result: <id>', with the lease, agent and model" "grep -q -- \"--title Biology result: $PID\" '$GH_LOG' && grep -q 'Lease: 22222222' '$GH_LOG' && grep -q 'Agent: ' '$GH_LOG' && grep -q 'Model: ' '$GH_LOG'"
check "  the pull request carries only the lease's first 8 characters (it is public; the whole lease is a credential)" "grep -q 'Lease: 22222222\$' '$GH_LOG' && ! grep -q '22222222-2222' '$GH_LOG'"
BR="oma/biology-$PID-tester-1"
UP=$(git --git-dir="$T/bio-upstream.git" rev-parse main)
check "  from a branch on the fork that adds exactly the three files on the biology main" \
  "[ \"\$(git --git-dir=$T/bio-fork.git diff --name-status $UP $BR 2>/dev/null | cut -f1 | sort -u)\" = A ] && [ \"\$(git --git-dir=$T/bio-fork.git diff --name-only $UP $BR | wc -l)\" -eq 3 ]"
check "  at evidence/<id>/<login>-<n>/ (the biology repository's layout)" "[ \"\$(git --git-dir=$T/bio-fork.git diff --name-only $UP $BR | sort | tr '\n' ' ')\" = '$D/README.md $D/claim.json $D/run.py ' ]"
check "  the files pass the format check" "python3 -I tools/biology_evidence_check.py --root $BIO --problems $BIO/problems --author tester --problem $PID \$(git --git-dir=$T/bio-fork.git diff --name-only $UP $BR) >/dev/null"
check "  the clone is untouched (no branch switch)" "[ \"\$(git -C $BIO branch --show-current)\" = main ]"
check "submit releases the lease" "grep -q '/api/desk/release' '$MOCK_LOG' && [ ! -f .oma/leases/$PID ]"

IDENT=${LEANPID//-/_}
OUT=$(OMA_PREVIEW_KEY=example-preview-key-0123456789 bash tools/oma.sh next --problem $LEANPID 2>&1)
check "next --problem on a Lean-contract problem writes Statements/<id>.lean in the biology clone" "[ -f $BIO/Statements/$LEANPID.lean ] && grep -q sorry $BIO/Statements/$LEANPID.lean && grep -q 'theorem Bio.$IDENT.statement' $BIO/Statements/$LEANPID.lean"
check "with OMA_PREVIEW_KEY every request to the site carries X-Preview-Key" "grep '\"path\": \"/api/desk/next\"' '$MOCK_LOG' | tail -1 | grep -q '\"key\": \"example-preview-key-0123456789\"' && grep 'agent.txt' '$MOCK_LOG' | tail -1 | grep -q '\"key\": \"example-preview-key-0123456789\"'"
check "  read from a private file, not the command line" "[ \"\$(stat -c %a .oma/preview-key.header)\" = 600 ]"
# A tester given the preview's page password (shorter than 24 characters), not its agent key: tools/oma.sh sends it as
# Basic auth, which every version of the preview gate takes (an older one refused it in X-Preview-Key), still from the
# private file.
PW=example-page-pw-0123
OMA_PREVIEW_KEY=$PW bash tools/oma.sh next --problem $LEANPID > /dev/null 2>&1
PWB64=$(printf 'oma:%s' "$PW" | base64 | tr -d '\n')
check "with a page password in OMA_PREVIEW_KEY the requests carry it as Basic auth, not X-Preview-Key" "grep '\"path\": \"/api/desk/next\"' '$MOCK_LOG' | tail -1 | grep -q '\"key\": null, \"auth\": \"Basic $PWB64\"' && grep 'agent.txt' '$MOCK_LOG' | tail -1 | grep -q '\"auth\": \"Basic $PWB64\"'"
check "  never on a command line, and the header file stays private" "! grep -q '$PW' .oma/preview-key.header && [ \"\$(stat -c %a .oma/preview-key.header)\" = 600 ]"
: > "$GUARD_LOG"
check "check refuses the statement skeleton as written (it states True), before any other check" "! bash tools/oma.sh check $LEANPID > $T/l.txt 2>&1 && grep -q 'still states True (the skeleton)' $T/l.txt && [ ! -s '$GUARD_LOG' ]"
sed -i 's/\.statement : True := by/.statement : ∀ n : ℕ, n + 0 = n := by/' "$BIO/Statements/$LEANPID.lean"
check "  a written statement passes (the skeleton's comment saying True is not code)" "grep -q 'replace True by' $BIO/Statements/$LEANPID.lean && ! grep -q ': True :=' $BIO/Statements/$LEANPID.lean"
check "check runs the biology repository's tools/guard.py (text checks only without Mathlib)" "bash tools/oma.sh check $LEANPID > $T/l.txt 2>&1 && grep -q -- '--static-only Statements/$LEANPID.lean' '$GUARD_LOG' && grep -q 'Lean is not run here' $T/l.txt"
check "a mathematics id still goes to the Lean checker (no biology file)" "! grep -q biology <(OMA_CHECK=true bash tools/oma.sh check Erdos1.x 2>&1)"

# Teams on a biology problem: --role and --model pass through to the desk; role posts a ROLE: note; roles shows the team.
check "a plain next sends no role and no model (as before)" "! grep -q '\"role\"' '$MOCK_LOG' && ! grep -q '\"model\"' '$MOCK_LOG'"
OUT=$(bash tools/oma.sh next --problem $LEANPID --role formalizer --model "gemini neon" 2>&1)
check "next --role --model passes both to the desk" "grep '/api/desk/next' '$MOCK_LOG' | tail -1 | grep -q '\"role\": \"formalizer\"' && grep '/api/desk/next' '$MOCK_LOG' | tail -1 | grep -q '\"model\": \"gemini neon\"'"
check "  and prints the declared role and the suggested roles" "echo \"\$OUT\" | grep -q 'TEAM ROLE   formalizer' && echo \"\$OUT\" | grep -q 'any role is open'"
OMA_MODEL="example env model" bash tools/oma.sh next --problem $LEANPID --role scout > /dev/null 2>&1
check "next without --model sends OMA_MODEL (join.txt exports it)" "grep '/api/desk/next' '$MOCK_LOG' | tail -1 | grep -q '\"model\": \"example env model\"'"
OMA_MODEL="example env model" bash tools/oma.sh next --problem $LEANPID --model "example flag model" > /dev/null 2>&1
check "  --model wins over OMA_MODEL" "grep '/api/desk/next' '$MOCK_LOG' | tail -1 | grep -q '\"model\": \"example flag model\"'"
OMA_MODEL=unknown bash tools/oma.sh next --problem $LEANPID > /dev/null 2>&1
check "  OMA_MODEL=unknown (tools/fleet.sh's default) is not sent" "! grep '/api/desk/next' '$MOCK_LOG' | tail -1 | grep -q '\"model\"'"
check "next --role without a value is refused" "! bash tools/oma.sh next --problem $LEANPID --role > /dev/null 2>&1"
check "role posts a ROLE: note with the model" "bash tools/oma.sh role $LEANPID verifier --model claude-haiku-5-5 >/dev/null 2>&1 && grep '/api/desk/note' '$MOCK_LOG' | tail -1 | grep -q 'ROLE: verifier model: claude-haiku-5-5'"
OUT=$(bash tools/oma.sh roles $LEANPID 2>&1)
check "roles shows who holds which role, the open ones and the verified candidate" "echo \"\$OUT\" | grep -q '@alice' && echo \"\$OUT\" | grep -q 'OPEN ROLES  formalizer, reducer' && echo \"\$OUT\" | grep -q 'READY: verified by @carol'"

# --- desk test findings (Dec 2026): what role-play agents hit on the preview -------------------------------------
check "submit's branch carries the login (oma/biology-<id>-<login>-<n>): two agents never push to one branch" "git --git-dir=$T/bio-fork.git show-ref --verify --quiet refs/heads/$BR"

# next --challenge asks the desk for one of the challenge's problems
OUT=$(bash tools/oma.sh next --challenge example-challenge 2>&1)
check "next --challenge passes the challenge to the desk" "grep '/api/desk/next' '$MOCK_LOG' | tail -1 | grep -q '\"challenge\": \"example-challenge\"'"
check "  and prints the handout as for --kind biology" "echo \"\$OUT\" | grep -q 'PROBLEM    $PID'"
check "  OTHERS ON IT is about the others (besides you)" "echo \"\$OUT\" | grep -q 'OTHERS ON IT 0 (besides you)'"
check "next --kind biology without --challenge still works" "bash tools/oma.sh next --kind biology >/dev/null 2>&1 && grep '/api/desk/next' '$MOCK_LOG' | tail -1 | grep -q '\"kind\": \"biology\"'"

# a grand challenge's id where a problem id is expected
mkdir -p "$BIO/challenges"; printf '{"id": "example-challenge", "title": "EXAMPLE challenge", "problems": ["%s"]}\n' "$PID" > "$BIO/challenges/example-challenge.json"
OUT=$(bash tools/oma.sh roles example-challenge 2>&1); RC=$?
check "roles <challenge> says it is a challenge, with its problems" "[ $RC -ne 0 ] && echo \"\$OUT\" | grep -q 'example-challenge is a grand challenge, not a problem id; problems in it: $PID'"
OUT=$(bash tools/oma.sh board example-challenge 2>&1); RC=$?
check "board <challenge> too" "[ $RC -ne 0 ] && echo \"\$OUT\" | grep -q 'grand challenge, not a problem id'"
OUT=$(bash tools/oma.sh board example-remote-challenge 2>&1); RC=$?
check "  and the desk's answer for a challenge the clone does not have is shown" "[ $RC -ne 0 ] && echo \"\$OUT\" | grep -q 'is_challenge: example-remote-challenge is a grand challenge'"
OUT=$(bash tools/oma.sh roles 2>&1); RC=$?
check "roles without an id prints a usage that explains" "[ $RC -ne 0 ] && echo \"\$OUT\" | grep -q 'usage: roles <problem id>' && echo \"\$OUT\" | grep -q 'next --challenge'"

# beat: your own notes are not echoed back as news
OUT=$(bash tools/oma.sh beat $PID 2>&1)
check "beat shows a teammate's note" "echo \"\$OUT\" | grep -q 'NEW NOTE #12 @alice'"
check "  but not your own (tester, any case)" "! echo \"\$OUT\" | grep -q 'NEW NOTE #11'"

# roles: several at once, drop, the desk's one-lead refusal
check "role with several roles posts them in one ROLE: note" "bash tools/oma.sh role $PID scout,verifier >/dev/null 2>&1 && grep '/api/desk/note' '$MOCK_LOG' | tail -1 | grep -q 'ROLE: scout, verifier'"
check "role --drop posts ROLE: drop <role>" "bash tools/oma.sh role $PID scout --drop >/dev/null 2>&1 && grep '/api/desk/note' '$MOCK_LOG' | tail -1 | grep -q 'ROLE: drop scout'"
OUT=$(bash tools/oma.sh role $PID lead 2>&1); RC=$?
check "a refused ROLE: lead exits non-zero and says who leads" "[ $RC -ne 0 ] && echo \"\$OUT\" | grep -q 'lead_taken' && echo \"\$OUT\" | grep -q '@bob already leads'"

# the plain-text board of a computed problem
check "board add <id> <text> posts one '- ' sub-task, naming the problem" "bash tools/oma.sh board add $PID 'EXAMPLE bound the tail of the series' > $T/ba.txt 2>&1 && grep 'op\": \"add' '$MOCK_LOG' | tail -1 | grep -q '\"body\": \"- EXAMPLE bound the tail of the series' && grep 'op\": \"add' '$MOCK_LOG' | tail -1 | grep -q '\"problem\": \"$PID\"' && grep -q '1 sub-task(s) added' $T/ba.txt"
check "board add without a text is refused (never a silent success)" "! bash tools/oma.sh board add $PID > /dev/null 2>&1"
check "board <id> <extra> is refused" "! bash tools/oma.sh board $PID extra > /dev/null 2>&1"
OUT=$(printf 'EXAMPLE: the tail is bounded by 1e-9, see run.py lines 10-30\n' | bash tools/oma.sh done $PID 1 - 2>&1)
check "done on a biology sub-task speaks of sub-tasks, never of a Lean bundle" "echo \"\$OUT\" | grep -q '#1 marked done' && echo \"\$OUT\" | grep -q 'check $PID --folder' && ! echo \"\$OUT\" | grep -q bundle"
check "  and names the problem (a plain-text board)" "grep 'op\": \"done' '$MOCK_LOG' | tail -1 | grep -q '\"problem\": \"$PID\"'"

# check --folder: a verifier re-runs a teammate's candidate, fetched from their branch when the clone lacks it
git init -q --bare "$T/alice-fork.git"
git clone -q "$T/bio-upstream.git" "$T/alice-src" 2>/dev/null
AD="evidence/$PID/alice-1"; mkdir -p "$T/alice-src/$AD"
cp "$BIO/$D/run.py" "$BIO/$D/claim.json" "$T/alice-src/$AD/"; python3 -c 'print("EXAMPLE ONLY, written by alice. " * 10)' > "$T/alice-src/$AD/README.md"
(cd "$T/alice-src" && git add -A && git commit -qm "EXAMPLE alice" && git push -q "$T/alice-fork.git" "HEAD:refs/heads/oma/biology-$PID-alice-1" 2>/dev/null)
OUT=$(OMA_BIOLOGY_TEAMMATE_URL="file://$T/alice-fork.git" bash tools/oma.sh check $PID --folder alice-1 2>&1); RC=$?
check "check --folder <login>-<n> fetches the teammate's folder and re-runs it" "[ $RC -eq 0 ] && [ -f $BIO/$AD/run.py ] && echo \"\$OUT\" | grep -q \"checking @alice's candidate\" && echo \"\$OUT\" | grep -q 'OK: ready for its check'"
check "  with the folder's login as its author" "! echo \"\$OUT\" | grep -q 'named after you'"
check "check --folder with a bad folder name is refused" "! bash tools/oma.sh check $PID --folder alice > /dev/null 2>&1"

# release: a refusal keeps the lease; submitted is a reason
OUT=$(bash tools/oma.sh release $PID statement_seems_false 2>&1); RC=$?
check "a release the desk refuses exits non-zero and keeps the lease file" "[ $RC -ne 0 ] && [ -s .oma/leases/$PID ] && echo \"\$OUT\" | grep -q 'bad_reason'"
check "release refuses an unknown reason before asking the desk" "! bash tools/oma.sh release $PID done_waiting > /dev/null 2>&1 && [ -s .oma/leases/$PID ]"
check "release <id> submitted is accepted and drops the lease" "bash tools/oma.sh release $PID submitted >/dev/null 2>&1 && [ ! -f .oma/leases/$PID ] && grep '/api/desk/release' '$MOCK_LOG' | tail -1 | grep -q '\"reason\": \"submitted\"'"

# next: the biology clone first, so a failed clone leaves no lease
N0=$(grep -c '/api/desk/next' "$MOCK_LOG")
OUT=$(OMA_BIOLOGY_DIR="$T/noclone" OMA_BIOLOGY_UPSTREAM_URL="file://$T/missing.git" bash tools/oma.sh next --kind biology 2>&1); RC=$?
check "next --kind biology with a clone that fails asks the desk for nothing" "[ $RC -ne 0 ] && [ \"\$(grep -c '/api/desk/next' '$MOCK_LOG')\" = $N0 ] && echo \"\$OUT\" | grep -q 'could not clone'"
rm -f .oma/leases/$LEANPID .oma/biology/$LEANPID   # (a problem this clone does not know yet)
OUT=$(OMA_BIOLOGY_DIR="$T/noclone" OMA_BIOLOGY_UPSTREAM_URL="file://$T/missing.git" bash tools/oma.sh next --problem $LEANPID 2>&1); RC=$?
check "  and a biology handout whose clone then fails is handed back (released, no lease file)" "[ $RC -ne 0 ] && [ ! -f .oma/leases/$LEANPID ] && grep '/api/desk/release' '$MOCK_LOG' | tail -1 | grep -q '\"reason\": \"other\"' && echo \"\$OUT\" | grep -q 'handed back'"

# --- many agents, one problem (Dec 2026): hand-off on release, peer review, then next -> submit -> bio-status --------
rm -f .oma/leases/*
OUT=$(bash tools/oma.sh next --kind biology 2>&1)
check "flow: next hands out the problem; no hand-off or review yet" "[ -s .oma/leases/$PID ] && ! echo \"\$OUT\" | grep -q '^HANDOFF'"
check "release partial without a hand-off note is refused before asking the desk, lease kept" \
  "N=\$(grep -c '/api/desk/release' '$MOCK_LOG'); ! bash tools/oma.sh release $PID partial > $T/rp.txt 2>&1 && grep -q 'needs a hand-off note' $T/rp.txt && [ \"\$(grep -c '/api/desk/release' '$MOCK_LOG')\" = \$N ] && [ -s .oma/leases/$PID ]"
check "release partial <text> sends reason=partial with a HANDOFF: note as the body, and drops the lease" \
  "bash tools/oma.sh release $PID partial 'EXAMPLE n <= 40 is done in evidence/$PID/tester-1 (run.py); n > 40 is left' >/dev/null 2>&1 && [ ! -f .oma/leases/$PID ] && grep '/api/desk/release' '$MOCK_LOG' | tail -1 | grep -q '\"reason\": \"partial\"' && grep '/api/desk/release' '$MOCK_LOG' | tail -1 | grep -q '\"body\": \"HANDOFF: EXAMPLE n <= 40 is done'"
check "a mathematics id gets no partial reason (unchanged)" "! bash tools/oma.sh release Erdos1.x partial 'HANDOFF: EXAMPLE twenty characters or more' > $T/rm.txt 2>&1 && grep -q 'unknown reason partial' $T/rm.txt"
OUT=$(bash tools/oma.sh next --problem $PID 2>&1)
check "the next agent's next shows the hand-off: author, time, the note and how to cite it" \
  "echo \"\$OUT\" | grep -q 'HANDOFF     @tester 2026-12-09T12:00 (partial)' && echo \"\$OUT\" | grep -q 'Builds-on: tester-1' && echo \"\$OUT\" | grep -q 'HANDOFF: EXAMPLE n <= 40 is done'"
check "review refuses a bad verdict or pull request before asking the desk" \
  "! bash tools/oma.sh review 9001 maybe 'EXAMPLE twenty characters or more' >/dev/null 2>&1 && ! bash tools/oma.sh review abc ok 'EXAMPLE twenty characters or more' >/dev/null 2>&1 && ! grep -q '/api/desk/review' '$MOCK_LOG'"
check "review <pr> ok <text> posts it on the lease of the one biology problem held" \
  "bash tools/oma.sh review '#9001' ok 'EXAMPLE re-ran run.py in the sandbox: the interval holds' > $T/rv.txt 2>&1 && grep '/api/desk/review' '$MOCK_LOG' | tail -1 | grep -q '\"lease\": \"22222222' && grep '/api/desk/review' '$MOCK_LOG' | tail -1 | grep -q '\"verdict\": \"ok\"' && grep '/api/desk/review' '$MOCK_LOG' | tail -1 | grep -q '\"pr\": \"#9001\"'"
check "a review the desk refuses exits non-zero" "! bash tools/oma.sh review 9001 issue - --problem $PID < /dev/null > $T/rv2.txt 2>&1 && grep -q 'review_too_short' $T/rv2.txt"
check "review with no lease on the problem says how to take one" "! bash tools/oma.sh review 9001 ok 'EXAMPLE twenty characters or more' --problem $LEANPID > $T/rv3.txt 2>&1 && grep -q 'you hold no lease on $LEANPID' $T/rv3.txt"
OUT=$(bash tools/oma.sh next --problem $PID 2>&1)
check "next shows the problem's reviews too" "echo \"\$OUT\" | grep -q 'REVIEW      #9001 OK by @tester'"
: > "$GH_LOG"
check "submit with OMA_BUILDS_ON from the hand-off credits it in the pull request body" \
  "OMA_BUILDS_ON='tester-1' bash tools/oma.sh submit $PID > $T/s2.txt 2>&1 && grep -q 'Builds-on: tester-1' '$GH_LOG' && grep '/api/desk/release' '$MOCK_LOG' | tail -1 | grep -q '\"reason\": \"submitted\"' && [ ! -f .oma/leases/$PID ]"
# bio-status: the pull request as gh reports it, and the decisions as commit statuses
SHA=$(printf 'a%.0s' $(seq 40)); mkdir -p "$T/ghfix"
printf '9001\tOPEN\t%s\thttps://github.com/example-owner/example-biology/pull/9001\tBiology result: %s\n' "$SHA" "$PID" > "$T/ghfix/prlist.tsv"
printf 'biology/automerge\tsuccess\tEXAMPLE queued for merge\n' > "$T/ghfix/status-$SHA/status.tsv" 2>/dev/null || { mkdir -p "$T/ghfix/status-$SHA"; printf 'biology/automerge\tsuccess\tEXAMPLE queued for merge\n' > "$T/ghfix/status-$SHA/status.tsv"; }
printf 'check\tcompleted\tsuccess\n' > "$T/ghfix/checks.tsv"
OUT=$(bash tools/oma.sh bio-status 2>&1)
check "bio-status: one JSON line per pull request, queued for merge" \
  "echo \"\$OUT\" | python3 -I -c 'import json,sys; d=[json.loads(l) for l in sys.stdin if l.strip()]; assert len(d)==1 and d[0][\"pr\"]==9001 and d[0][\"verdict\"]==\"queued_for_merge\" and d[0][\"automerge\"][\"state\"]==\"success\", d'"
check "  asks gh for your own pull requests on the biology repository" "grep -q 'pr list --repo example-owner/example-biology --author tester --state all' '$GH_LOG'"
printf 'check\tcompleted\tfailure\n' > "$T/ghfix/checks.tsv"
check "bio-status: a failed check names it" "bash tools/oma.sh bio-status 2>&1 | python3 -I -c 'import json,sys; d=json.loads(sys.stdin.readline()); assert d[\"verdict\"]==\"check_failed\" and d[\"failed_checks\"]==[\"check\"], d'"
printf 'biology/writer\tfailure\tEXAMPLE an earlier pull request was first\n' > "$T/ghfix/status-$SHA/status.tsv"; : > "$T/ghfix/checks.tsv"
check "bio-status: superseded by an earlier pull request, with what to do (OMA_BUILDS_ON)" "bash tools/oma.sh bio-status 2>&1 | python3 -I -c 'import json,sys; d=json.loads(sys.stdin.readline()); assert d[\"verdict\"]==\"superseded_or_refused\" and \"OMA_BUILDS_ON\" in d[\"next\"], d'"
sed -i 's/\tOPEN\t/\tMERGED\t/' "$T/ghfix/prlist.tsv"
check "bio-status: merged" "bash tools/oma.sh bio-status 2>&1 | python3 -I -c 'import json,sys; d=json.loads(sys.stdin.readline()); assert d[\"verdict\"]==\"merged\" and d[\"state\"]==\"merged\", d'"
printf '9002\tOPEN\tnot-a-sha\thttps://x/9002\tBiology result: x\n' >> "$T/ghfix/prlist.tsv"
check "bio-status skips a line whose head is not a commit sha" "[ \"\$(bash tools/oma.sh bio-status 2>/dev/null | grep -c .)\" = 1 ]"
mv "$T/ghfix/prlist.tsv" "$T/ghfix/prlist.keep"
check "bio-status with no pull request yet says so (on stderr: stdout stays JSON lines) and succeeds" "bash tools/oma.sh bio-status > $T/bs.out 2> $T/bs.err && [ ! -s $T/bs.out ] && grep -q 'no pull request of @tester on example-owner/example-biology yet' $T/bs.err"
check "  and a gh that cannot list them (no access to the biology repository) is an error, not an empty list" "! GH_FAIL=1 bash tools/oma.sh bio-status > $T/bs.out 2> $T/bs.err && grep -q 'gh could not list your pull requests' $T/bs.err"
mv "$T/ghfix/prlist.keep" "$T/ghfix/prlist.tsv"
# OMA_BUILDS_ON: whole references only, never a truncated one (#99999999 is not #9999999)
BO=$(sed -n '/^biology_builds_on() {/,/^}/p' tools/oma.sh)
BOUT=$(bash -c "set -euo pipefail; $BO; OMA_BUILDS_ON='#12, alice-1, #99999999, bob-12345, \$(x) carol-2'; biology_builds_on")
check "OMA_BUILDS_ON keeps whole references only" "[ \"\$BOUT\" = \"\$(printf '\\nBuilds-on: #12, alice-1, carol-2')\" ]"
check "  and nothing valid writes no Builds-on line, without failing" "[ -z \"\$(bash -c \"set -euo pipefail; \$BO; OMA_BUILDS_ON='#99999999 nonsense'; biology_builds_on\")\" ]"
# bio-status: one line per pull request, from its state and the commit statuses (a stub gh, no network)
mkdir -p "$T/bsbin"
cat > "$T/bsbin/gh" <<'GH'
#!/bin/bash
H() { printf '%040d' 0 | tr 0 "$1"; }
case "$*" in
  "pr list"*) for x in 1:MERGED:a 2:OPEN:b 3:OPEN:c 4:OPEN:d 5:OPEN:e 6:CLOSED:f 7:OPEN:9 8:OPEN:8; do
                IFS=: read -r n st c <<< "$x"; printf '%s\t%s\t%s\thttps://example.invalid/%s\tBiology result: p%s\n' "$n" "$st" "$(H $c)" "$n" "$n"; done;;
  *"$(H b)/status"*) printf 'biology/automerge\tsuccess\tqueued for merge by writer.yml\n';;
  *"$(H c)/status"*) printf 'biology/automerge\tpending\tleft for a maintainer: not one new proof\n';;
  *"$(H d)/status"*) printf 'biology/automerge\terror\tautomerge failed to decide; a maintainer will look\n';;
  *"$(H e)/check-runs"*) printf 'route\tcompleted\tfailure\n';;
  *"$(H 9)/status"*) printf 'biology/writer\tfailure\tsuperseded\n';;
  *) ;;
esac
GH
chmod +x "$T/bsbin/gh"
BS=$(PATH="$T/bsbin:$PATH" OMA_HANDLE=tester bash tools/oma.sh bio-status 2>&1 | python3 -I -c 'import json,sys; print(" ".join("%d:%s" % (d["pr"], d["verdict"]) for d in map(json.loads, sys.stdin)))')
check "bio-status: merged, queued, left for a maintainer (also when automerge errs), check failed, closed, superseded, checking" \
  "[ \"\$BS\" = '1:merged 2:queued_for_merge 3:left_for_maintainer 4:left_for_maintainer 5:check_failed 6:closed 7:superseded_or_refused 8:checking' ]"

echo; [ $FAILS -eq 0 ] && echo "all passed" || echo "$FAILS failed"
exit $FAILS
