#!/usr/bin/env python3
"""Tests of tools/biology_challenges_check.py (the biology grand challenges). No network.
Run: python3 -I tests/test_biology_challenges.py

The cases in tests/biology_challenges_fixtures.json are shared with tests/biology-challenges.test.mjs
(lib/biology-challenges-core.ts): both implementations must give exactly the same errors. Every object there is a
clearly marked example, not a challenge. The real files in content/biology/challenges are checked here too, against the
real biology catalogue: CI fails on a missing field or an unknown problem id.
"""
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.join(HERE, "..")
sys.path.insert(0, os.path.join(ROOT, "tools"))
import biology_challenges_check as cc  # noqa: E402

FAIL = 0
TOOL = os.path.join(ROOT, "tools", "biology_challenges_check.py")


def ok(cond, name):
    global FAIL
    print(("ok   " if cond else "FAIL ") + name)
    FAIL += not cond


fx = json.load(open(os.path.join(HERE, "biology_challenges_fixtures.json"), encoding="utf-8"))
for c in fx["cases"]:
    probs = set(c["problems"]) if c["problems"] is not None else None
    got = cc.check(c["obj"], c["filename"], probs)
    ok(got == c["errors"], f"fixture: {c['name']}" + ("" if got == c["errors"] else f" (got {got})"))
ok(any(c["errors"] == [] for c in fx["cases"]) and sum(bool(c["errors"]) for c in fx["cases"]) >= 10, "fixtures hold valid and invalid cases")

# the real challenges: valid, every problem id in the real catalogue, at least one problem each for now
catalogue = cc.known_problems()
ok(len(catalogue) > 0, "the biology catalogue is found")
files = sorted(f for f in os.listdir(cc.DIR) if f.endswith(".json")) if os.path.isdir(cc.DIR) else []
ok(len(files) >= 1, "content/biology/challenges has challenge files")
for f in files:
    errs = cc.check_file(os.path.join(cc.DIR, f), catalogue)
    ok(errs == [], f"challenge file {f} is valid" + ("" if not errs else f" ({errs})"))
ok(all(not f.startswith("example") for f in files), "no example file among the real challenges")
real = [json.load(open(os.path.join(cc.DIR, f), encoding="utf-8")) for f in files]
ok(all(c["candidates"] == [] or all(k["status"] == "in review" for k in c["candidates"]) for c in real), "every real candidate is in review")
ok(all(all(k in c for k in cc.DISEASE_KEYS) for c in real), "every real challenge has disease, headline, plain and order")
ok(len({c.get("order") for c in real}) == len(real), "every real challenge has its own order")

# the catalogue check uses the real problem files: an id that is not a file is refused
base = next(c["obj"] for c in fx["cases"] if c["name"] == "valid challenge")
ok(cc.check(dict(base, problems=["no-such-biology-problem"]), "example-challenge.json") == [], "without a catalogue, ids are not checked")
ok(cc.check(dict(base, problems=["no-such-biology-problem"]), "example-challenge.json", catalogue) ==
   ["problems: unknown biology problem ids: no-such-biology-problem"], "an id outside the real catalogue is refused")
some = sorted(catalogue)[0]
ok(cc.check(dict(base, problems=[some]), "example-challenge.json", catalogue) == [], "a real problem id is accepted")
ok(cc.check(dict(base, problems=[f"x{i:04d}-problem" for i in range(cc.MAX_PROBLEMS + 1)]), "example-challenge.json") ==
   [f"problems: a list of at most {cc.MAX_PROBLEMS} biology problem ids"], "too many problems refused")

# command line
with tempfile.TemporaryDirectory() as d:
    p = os.path.join(d, "example-challenge.json")
    json.dump(dict(base, problems=[some]), open(p, "w"))
    r = subprocess.run([sys.executable, "-I", TOOL, p], capture_output=True, text=True)
    ok(r.returncode == 0 and r.stdout.strip().endswith("OK"), "CLI: valid file exits 0")
    json.dump(dict(base, problems=["no-such-biology-problem"]), open(p, "w"))
    r = subprocess.run([sys.executable, "-I", TOOL, p], capture_output=True, text=True)
    ok(r.returncode == 1 and "unknown biology problem ids: no-such-biology-problem" in r.stdout, "CLI: unknown problem id exits 1 with the reason")
    b = {k: v for k, v in base.items() if k != "honest_scope"}
    json.dump(b, open(p, "w"))
    r = subprocess.run([sys.executable, "-I", TOOL, p], capture_output=True, text=True)
    ok(r.returncode == 1 and "missing keys: honest_scope" in r.stdout, "CLI: missing field exits 1 with the reason")
    open(p, "w").write("{not json")
    r = subprocess.run([sys.executable, "-I", TOOL, p], capture_output=True, text=True)
    ok(r.returncode == 1 and "not valid JSON" in r.stdout, "CLI: broken JSON exits 1")
    open(p, "w").write(json.dumps(dict(base, problems=[some])) + " " * cc.MAX_BYTES)
    r = subprocess.run([sys.executable, "-I", TOOL, p], capture_output=True, text=True)
    ok(r.returncode == 1 and "larger than" in r.stdout, "CLI: oversized file exits 1")
r = subprocess.run([sys.executable, "-I", TOOL], capture_output=True, text=True)
ok(r.returncode == 0 and r.stdout.count(": OK") == len(files), "CLI: no argument checks every real challenge")

print(f"\n{'FAILED' if FAIL else 'all passed'} ({FAIL} failures)")
sys.exit(1 if FAIL else 0)
