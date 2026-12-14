#!/usr/bin/env python3
"""Check the biology grand challenges (content/biology/challenges/<id>.json).

A grand challenge ("Contain epidemics", "Understand cancer as an evolutionary process", ...) is a page that states a
big goal honestly, says what solving its problems would and would not achieve, and lists the precise problems of the
biology catalogue (content/biology/problems/<id>.json) that feed into it. Problems not yet in the catalogue can be
listed as candidates, always "in review": a candidate becomes a problem only when the maintainers add its file (with
its verification contract) and move its title into "problems".

Run on every challenge file (CI, tests/test_biology_challenges.py):
    python3 -I tools/biology_challenges_check.py
or on some files:
    python3 -I tools/biology_challenges_check.py content/biology/challenges/epidemics.json

The same rules are in lib/biology-challenges-core.ts (checkChallenge), which the site uses to skip a malformed file;
tests/biology_challenges_fixtures.json holds the cases both must agree on.
"""
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from biology_check import BAD_RE, ID_RE, JS_WS, URL_RE  # noqa: E402  (-I leaves the script's directory off sys.path)

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
DIR = os.path.join(ROOT, "content", "biology", "challenges")
PROBLEMS_DIR = os.path.join(ROOT, "content", "biology", "problems")

KEYS = ["id", "title", "goal", "honest_scope", "why_math", "problems", "candidates", "references"]
# the plain-language "disease" view of a challenge (shown first on /biology): disease, headline, plain and order come
# together or not at all; plain_sources (the sources of every figure in plain) and agent_tasks are optional
OPTIONAL_KEYS = ["disease", "headline", "plain", "plain_sources", "order", "agent_tasks"]
DISEASE_KEYS = ["disease", "headline", "plain", "order"]
TASK_KEYS = ["text", "problems"]
MAX_TASKS = 4
MAX_ORDER = 99
SCOPE_KEYS = ["would", "would_not"]
CANDIDATE_KEYS = ["title", "one_line", "status"]
CANDIDATE_OPTIONAL = ["references"]
CANDIDATE_STATUS = ["in review"]
LIMITS = {"title": (8, 80), "goal": (40, 600), "would": (40, 1200), "would_not": (40, 1200), "why_math": (80, 2000),
          "candidate_title": (8, 160), "one_line": (20, 400),
          "disease": (3, 60), "headline": (20, 200), "plain": (80, 900), "task": (10, 200)}
MAX_PROBLEMS = 40
MAX_CANDIDATES = 40
MAX_REFERENCES = 12
MAX_BYTES = 30000


def known_problems(directory=None):
    """Ids of the problems in the biology catalogue (one file content/biology/problems/<id>.json each)."""
    d = directory or PROBLEMS_DIR
    if not os.path.isdir(d):
        return set()
    return {f[:-5] for f in os.listdir(d) if f.endswith(".json")}


def _len(v):
    return len(v.strip(JS_WS))


def _is_int(v):
    """An integer as JavaScript sees it: 3 or 3.0 (JSON.parse cannot tell them apart), never a boolean."""
    return (isinstance(v, int) and not isinstance(v, bool)) or (isinstance(v, float) and v.is_integer())


def _refs_ok(refs, lo):
    return isinstance(refs, list) and lo <= len(refs) <= MAX_REFERENCES and \
        all(isinstance(u, str) and len(u) <= 400 and URL_RE.fullmatch(u) for u in refs) and len(set(refs)) == len(refs)


def check(obj, filename, problems=None):
    """Return the list of format errors of one challenge (empty when valid). `filename` is the file's base name (None
    to skip the name check); `problems` the set of known problem ids (None to skip the catalogue check)."""
    if not isinstance(obj, dict):
        return ["the file must hold one JSON object"]
    errs = []
    missing = [k for k in KEYS if k not in obj]
    unknown = [k for k in obj if k not in KEYS and k not in OPTIONAL_KEYS]
    if missing:
        errs.append("missing keys: " + ", ".join(sorted(missing)))
    if unknown:
        errs.append("unknown keys: " + ", ".join(sorted(unknown)))
    if errs:
        return errs

    cid = obj["id"]
    if not isinstance(cid, str) or not ID_RE.fullmatch(cid):
        errs.append("id: 5 to 71 characters, lowercase letters, digits and hyphens")
    elif filename is not None and filename != f"{cid}.json":
        errs.append(f"the file must be named content/biology/challenges/{cid}.json")

    def text(name, v, limit):
        lo, hi = LIMITS[limit]
        if not isinstance(v, str) or not (lo <= _len(v) <= hi):
            errs.append(f"{name}: text of {lo} to {hi} characters")
        elif BAD_RE.search(v):
            errs.append(f"{name}: no HTML, links or TeX file commands; plain text only")

    text("title", obj["title"], "title")
    text("goal", obj["goal"], "goal")
    text("why_math", obj["why_math"], "why_math")

    scope = obj["honest_scope"]
    if not isinstance(scope, dict) or sorted(scope) != sorted(SCOPE_KEYS):
        errs.append("honest_scope: an object with exactly would and would_not")
    else:
        text("honest_scope.would", scope["would"], "would")
        text("honest_scope.would_not", scope["would_not"], "would_not")

    probs = obj["problems"]
    if not isinstance(probs, list) or len(probs) > MAX_PROBLEMS or not all(isinstance(p, str) for p in probs):
        errs.append(f"problems: a list of at most {MAX_PROBLEMS} biology problem ids")
        probs = []
    else:
        if len(set(probs)) != len(probs):
            errs.append("problems: each id at most once")
        if problems is not None:
            bad = sorted({p for p in probs if p not in problems})
            if bad:
                errs.append("problems: unknown biology problem ids: " + ", ".join(bad))

    cands = obj["candidates"]
    if not isinstance(cands, list) or len(cands) > MAX_CANDIDATES:
        errs.append(f"candidates: a list of at most {MAX_CANDIDATES} entries")
        cands = []
    else:
        for i, c in enumerate(cands):
            where = f"candidates[{i}]"
            if not isinstance(c, dict):
                errs.append(f"{where}: an object with title, one_line and status")
                continue
            miss = [k for k in CANDIDATE_KEYS if k not in c]
            unk = [k for k in c if k not in CANDIDATE_KEYS and k not in CANDIDATE_OPTIONAL]
            if miss:
                errs.append(f"{where}: missing keys: " + ", ".join(sorted(miss)))
            if unk:
                errs.append(f"{where}: unknown keys: " + ", ".join(sorted(unk)))
            if miss or unk:
                continue
            text(f"{where}.title", c["title"], "candidate_title")
            text(f"{where}.one_line", c["one_line"], "one_line")
            if c["status"] not in CANDIDATE_STATUS:
                errs.append(f'{where}.status: "in review" (a candidate becomes a problem only when its file is added)')
            if "references" in c and not _refs_ok(c["references"], 1):
                errs.append(f"{where}.references: 1 to {MAX_REFERENCES} different https links")

    if not probs and not cands:
        errs.append("a challenge lists at least one problem or candidate")
    if not _refs_ok(obj["references"], 1):
        errs.append(f"references: 1 to {MAX_REFERENCES} different https links")

    # the plain-language disease view
    given = [k for k in DISEASE_KEYS if k in obj]
    if given and len(given) < len(DISEASE_KEYS):
        errs.append(", ".join(DISEASE_KEYS) + ": all four together or none; missing: " +
                    ", ".join(sorted(k for k in DISEASE_KEYS if k not in obj)))
    for k in ("disease", "headline", "plain"):
        if k in obj:
            text(k, obj[k], k)
    if "order" in obj:
        o = obj["order"]
        if not _is_int(o) or not (1 <= o <= MAX_ORDER):
            errs.append(f"order: an integer from 1 to {MAX_ORDER}")
    if "plain_sources" in obj and not _refs_ok(obj["plain_sources"], 1):
        errs.append(f"plain_sources: 1 to {MAX_REFERENCES} different https links")
    if "agent_tasks" in obj:
        tasks = obj["agent_tasks"]
        if not isinstance(tasks, list) or not (1 <= len(tasks) <= MAX_TASKS):
            errs.append(f"agent_tasks: a list of 1 to {MAX_TASKS} tasks")
        else:
            mine = set(probs)
            for i, t in enumerate(tasks):
                where = f"agent_tasks[{i}]"
                if not isinstance(t, dict) or sorted(t) != sorted(TASK_KEYS):
                    errs.append(f"{where}: an object with exactly text and problems")
                    continue
                text(f"{where}.text", t["text"], "task")
                ps = t["problems"]
                if not isinstance(ps, list) or not ps or not all(isinstance(p, str) for p in ps) or len(set(ps)) != len(ps):
                    errs.append(f"{where}.problems: 1 or more different problem ids")
                else:
                    bad = sorted({p for p in ps if p not in mine})
                    if bad:
                        errs.append(f"{where}.problems: not in this challenge's problems: " + ", ".join(bad))
    return errs


def check_file(path, problems=None):
    name = os.path.basename(path)
    try:
        if os.path.getsize(path) > MAX_BYTES:
            return [f"larger than {MAX_BYTES // 1000} KB"]
        obj = json.load(open(path, encoding="utf-8"))
    except Exception as e:
        return [f"not valid JSON ({e})"]
    return check(obj, name, known_problems() if problems is None else problems)


def main(paths):
    if not paths:
        paths = sorted(os.path.join(DIR, f) for f in os.listdir(DIR) if f.endswith(".json")) if os.path.isdir(DIR) else []
        if not paths:
            print("no challenge file in content/biology/challenges")
            return 0
    problems = known_problems()
    bad = 0
    for p in paths:
        errs = check_file(p, problems)
        print(f"{p}: " + ("OK" if not errs else "\n  - " + "\n  - ".join(errs)))
        bad += bool(errs)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
