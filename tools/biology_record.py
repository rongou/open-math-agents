#!/usr/bin/env python3
"""Record a checked contribution to a biology problem in content/biology/results.json (maintainer tool, run locally
after merging a "Biology result: <id>" pull request whose check passed and which people have read).

    python3 -I tools/biology_record.py --problem <id> --pr <number> --outcome <outcome> --by <login>[,<login>...] \
        --summary "<one line>" [--signed-off] [--date YYYY-MM-DD]

The outcome must be one the problem's contract allows (lib/biology-core.ts ALLOWED_OUTCOMES):
  lean: proved | disproved    certified: certified    reproducible: reproduced    review: reviewed
Only a signed-off Lean proof or disproof marks a problem settled on the site. Nothing is sent anywhere: commit the file.
"""
import argparse
import datetime as dt
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import biology_check  # noqa: E402

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
RESULTS = os.path.join(ROOT, "content", "biology", "results.json")
ALLOWED = {"lean": ["proved", "disproved"], "certified": ["certified"], "reproducible": ["reproduced"], "review": ["reviewed"]}


def record(data, problem, pr, outcome, by, summary, signed_off=False, date=None, problems_dir=None):
    """Return (new data, None) or (None, error). `problem` is the problem's id; its contract is read from the catalogue."""
    d = problems_dir or biology_check.DIR
    path = os.path.join(d, f"{problem}.json")
    if not biology_check.ID_RE.fullmatch(problem or "") or not os.path.isfile(path):
        return None, f"{problem} is not a biology problem of the catalogue"
    p = json.load(open(path, encoding="utf-8"))
    if biology_check.check(p, f"{problem}.json"):
        return None, f"{problem}.json does not pass tools/biology_check.py"
    v = p["verify"]
    if outcome not in ALLOWED[v]:
        return None, f"the {v} contract allows only: {', '.join(ALLOWED[v])}"
    if signed_off and v != "lean" and outcome not in ("certified", "reviewed"):
        return None, "sign-off applies to Lean proofs, certified bounds and reviewed arguments"
    logins = [b.strip().lstrip("@") for b in by if b.strip()]
    if not logins or not all(biology_check.LOGIN_RE.fullmatch(b) for b in logins):
        return None, "--by: GitHub logins"
    if not (isinstance(pr, int) and pr > 0):
        return None, "--pr: the pull request number"
    s = (summary or "").strip()
    if not (5 <= len(s) <= 300) or biology_check.BAD_RE.search(s):
        return None, "--summary: one line of 5 to 300 characters, no HTML"
    date = date or dt.date.today().isoformat()
    if not re.fullmatch(r"\d{4}-\d{2}-\d{2}", date):
        return None, "--date: YYYY-MM-DD"
    rs = list(data.get("results", []))
    if any(r.get("pr") == pr and r.get("problem") == problem for r in rs):
        return None, f"pull request #{pr} is already recorded for {problem}"
    entry = {"problem": problem, "verify": v, "outcome": outcome, "by": logins, "pr": pr, "date": date, "summary": s}
    if signed_off:
        entry["signed_off"] = True
    return {**data, "results": rs + [entry]}, None


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.strip().splitlines()[0])
    ap.add_argument("--problem", required=True)
    ap.add_argument("--pr", required=True, type=int)
    ap.add_argument("--outcome", required=True)
    ap.add_argument("--by", required=True)
    ap.add_argument("--summary", required=True)
    ap.add_argument("--signed-off", action="store_true")
    ap.add_argument("--date")
    a = ap.parse_args(argv)
    data = json.load(open(RESULTS, encoding="utf-8"))
    new, err = record(data, a.problem, a.pr, a.outcome, a.by.split(","), a.summary, a.signed_off, a.date)
    if err:
        print(f"not recorded: {err}")
        return 1
    with open(RESULTS, "w", encoding="utf-8") as f:
        json.dump(new, f, ensure_ascii=False, indent=2)
        f.write("\n")
    print(f"recorded: {a.problem} {a.outcome} (#{a.pr}); commit content/biology/results.json")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
