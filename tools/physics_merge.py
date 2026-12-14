#!/usr/bin/env python3
"""Trusted stage for physics contributions ("Physics result: <id>" pull requests): merges the ones whose
physics-check run passed and whose result a machine can establish, records them in content/physics/results.json, and
so credits the author (the site's ledger reads results.json: lib/ledgercore.ts physicsCredits).

    python3 -I tools/physics_merge.py [--retrigger-only] [--max-calls N]
    env: GH_TOKEN (writes: merges, comments, labels, results.json), GH_READ_TOKEN (optional, reads and re-triggers;
         an App installation token, whose close/reopen starts a new physics-check run), REPO, SWITCH (file path),
         PHYSICS_CHECKS (the repository variable, read by the workflow on main: "off" stops re-triggers),
         PHYSICS_RETRIGGER_MAX (re-triggers per pass, default 20; 0: none), PRIORITY (file path, default
         .github/physics-priority)

Run by .github/workflows/physics-merge.yml from main. It never checks out, imports or runs pull request code: the
pull request's files are read from the API as data, pinned to the head commit that was checked, and checked with
main's tools (physics_evidence_check.check, physics_claim.compare). run.py is only parsed (ast.parse, never compiled
or run) to tell copies apart. The program itself was re-run by physics-check.yml in a container without network; from
that run only its last output line is taken (artifact physics-result), and it is compared again here with claim.json.

A green physics-check run alone proves nothing: pull_request runs use the workflow file of the pull request's merge
commit, which the contributor controls. So a pull request is merged only when ALL of these hold:
  - open, into main, not a draft, title exactly "Physics result: <id>" of a problem whose contract is in AUTOMATIC.
    AUTOMATIC is EMPTY: every contribution is held (label physics-hold) after the checks below. A certified program
    prints its own enclosure, and no machine check tells a rigorous enclosure from a computed guess ([1/3, 1/3],
    str(Fraction(3, 10)), ...); a reproduction is compared with the contributor's own claim.json only (print(42) with
    {"result": 42} passes). A maintainer or reviewer agent merges those and records them with
    tools/physics_record.py (--signed-off for points, --interval for a certified bound);
  - its physics-check run for the CURRENT head commit concluded success, and the run's artifact names this pull
    request and head; the files, read at that head (compare main...head, then the head's own trees), are only ADDED
    regular files (mode 100644, sizes checked before any download) in one folder evidence/physics/<id>/<author>-<n>/,
    so that run used main's workflow; the folder is not on main yet;
  - main's format check passes on those files, and the run's output line satisfies claim.json;
  - copies: run.py, normalised (syntax tree without comments, docstrings, `pass`, unused constant assignments, with
    local names renamed in order; it is beaten by trivial rewrites such as 41 + 1 for 42, x = 42; print(x), an unused
    import, flush=True, `if True:`, `assert 1`, int('42'): good enough to order honest filers, NOT an anti-cheat for
    points, which need a reviewer's sign-off), is not the program of a result on main, of one merged earlier in this pass, nor of
    an open pull request whose check passed EARLIER (the earliest passing run wins, whatever the numbers); one
    reproduction per person and problem.
Nothing is ever closed or refused automatically: anything doubtful is held (one comment, label physics-hold).
Merge order: label physics-unrecorded, merge (squash, pinned to the checked head, the record in the commit message),
then the "accepted" comment with the record; results.json is written once per pass, only if it changes, and the label
is removed only for pull requests whose record is in it. A merge whose record was lost is recovered from the latest
record comment, else from the merge commit's message.

Switch: the first line of .github/physics-merge on main: off | dry N | apply N (N merges at most per run).
dry: reads and reports only; it makes NO write at all (no comment, label, merge, close or reopen).
--retrigger-only: a maintainer's explicit command: only re-triggers (close/reopen) pull requests whose run was
skipped by the former gate, once each (label physics-retriggered); merges nothing. In apply mode the pass re-triggers
too. Exit status 0 unless the tool failed or a pull request could not be reopened.
Re-trigger order: at most PHYSICS_RETRIGGER_MAX per pass (0: none). The pull requests listed in .github/physics-priority
on main (one number per line, '#' starts a comment; no file or an empty one: no priority) go first, in the file's
order, then the others in filing order. It orders re-triggers only: decisions, holds and merges (who filed first) keep
the filing order. A failed close stops the re-triggers of the pass (e.g. GitHub's rate limit).
"""
import argparse
import ast
import base64
import datetime as dt
import hashlib
import io
import json
import os
import re
import subprocess
import sys
import time
import urllib.parse
import zipfile
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import physics_check  # noqa: E402
import physics_claim  # noqa: E402
import physics_evidence_check as ev  # noqa: E402
import physics_record  # noqa: E402

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
RESULTS_PATH = "content/physics/results.json"
WORKFLOW = ".github/workflows/physics-check.yml"
TITLE_RE = re.compile(r"^Physics result: *([a-z0-9][a-z0-9-]{4,70}) *$")
DIR_RE = re.compile(r"^evidence/physics/([a-z0-9-]+)/([A-Za-z0-9-]+)-([0-9]+)$")
SHA_RE = re.compile(r"^[0-9a-f]{40}$")
HOLD, PENDING, RETRIGGERED = "physics-hold", "physics-unrecorded", "physics-retriggered"
MARK = "<!-- physics-merge record: "
# Contracts merged without a person: none. A reproduction only shows that the program prints what its own claim.json
# says (print(42) with {"result": 42} passes), and a certified program prints its own enclosure: both are checked and
# held for a reviewer. The merge machinery below is kept, tested, for a contract a machine can establish one day.
AUTOMATIC = ()
CHECKED = ("certified", "reproducible")  # contracts whose program physics-check re-runs
AMBIENT = "gh-login"
MAX_FILES, MAX_FILE, MAX_TOTAL = 10, 200_000, 1_000_000
PER_PROBLEM = 8      # pull requests of one problem examined per pass (spam cannot use up the call budget)
RESERVE = 25         # API calls kept for recording what was merged
BOT = "github-actions[bot]"


# --- pure rules (tests/test_physics_merge.py) ---------------------------------------------------------------------

def parse_switch(text):
    """('off'|'dry'|'apply', n). Anything unreadable is off."""
    first = (text or "").splitlines()[0].strip() if (text or "").strip() else ""
    m = re.fullmatch(r"(dry|apply) +([0-9]{1,3})", first)
    if m and int(m.group(2)) > 0:
        return m.group(1), int(m.group(2))
    return "off", 0


def parse_priority(text):
    """[pull request numbers] of .github/physics-priority: one per line, '#' starts a comment, first occurrence kept.
    A line that is not a number is ignored."""
    out = []
    for line in (text or "").splitlines():
        s = line.split("#", 1)[0].strip()
        if re.fullmatch(r"[0-9]{1,9}", s) and int(s) > 0 and int(s) not in out:
            out.append(int(s))
    return out


def retrigger_order(numbers, priority):
    """numbers (in filing order) reordered for re-triggers: those in priority first, in its order, then the rest."""
    rank = {n: i for i, n in enumerate(priority or ())}
    first = sorted((n for n in numbers if n in rank), key=rank.get)
    return first + [n for n in numbers if n not in rank]


def line_key(src):
    """Fallback key for a program that does not parse: comments, blank lines and all spacing removed."""
    lines = []
    for line in (src or "").replace("\r\n", "\n").split("\n"):
        s = line.split("#", 1)[0] if "#" in line and not re.search(r"[\"']", line.split("#", 1)[0]) else line
        s = re.sub(r"\s+", "", s)
        if s and s != "pass":
            lines.append(s)
    return "lines:" + hashlib.sha256("\n".join(lines).encode()).hexdigest()


class _Normalise(ast.NodeTransformer):
    """Drops what does not change a computation and renames the program's own names in order of appearance."""

    def __init__(self, loaded):
        self.loaded, self.names = loaded, {}

    def name(self, n):
        if n is None:
            return None
        if n not in self.names:
            self.names[n] = f"v{len(self.names)}"
        return self.names[n]

    def useless(self, st):
        if isinstance(st, ast.Pass):
            return True
        if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant):
            return True  # docstrings, bare literals
        if isinstance(st, (ast.Assign, ast.AnnAssign)):
            targets = st.targets if isinstance(st, ast.Assign) else [st.target]
            value = st.value
            simple = value is None or isinstance(value, (ast.Constant, ast.Name)) or (
                isinstance(value, ast.Tuple) and all(isinstance(e, ast.Constant) for e in value.elts))
            return simple and all(isinstance(t, ast.Name) and t.id not in self.loaded for t in targets)
        return False

    def generic_visit(self, node):
        for field in ("body", "orelse", "finalbody"):
            body = getattr(node, field, None)
            if isinstance(body, list) and body and isinstance(body[0], ast.stmt):
                setattr(node, field, [s for s in body if not self.useless(s)])
        return super().generic_visit(node)

    def visit_Name(self, node):
        if node.id in self.bound_names:
            node.id = self.name(node.id)
        return node

    def visit_arg(self, node):
        node.arg = self.name(node.arg)
        node.annotation = None
        return self.generic_visit(node)

    def _def(self, node):
        node.name = self.name(node.name)
        return self.generic_visit(node)

    visit_FunctionDef = visit_AsyncFunctionDef = visit_ClassDef = _def

    def visit_alias(self, node):
        node.asname = self.name(node.asname or node.name.split(".")[0])
        return node

    def visit_ExceptHandler(self, node):
        node.name = self.name(node.name)
        return self.generic_visit(node)

    def visit_Global(self, node):
        node.names = [self.name(n) for n in node.names]
        return node

    visit_Nonlocal = visit_Global


def code_key(src):
    """Hash of a program up to what does not change what it computes: comments, docstrings, blank lines, spacing and
    tabs, `pass`, constant assignments to names never read, annotations, and the program's own names (renamed in order
    of appearance; library and built-in names are kept). The program is parsed, never compiled or run."""
    try:
        tree = ast.parse((src or "").replace("\r\n", "\n"))
        loaded, bound = set(), set()
        for n in ast.walk(tree):
            if isinstance(n, ast.Name):
                (loaded if isinstance(n.ctx, ast.Load) else bound).add(n.id)
            elif isinstance(n, ast.arg):
                bound.add(n.arg)
            elif isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                bound.add(n.name)
            elif isinstance(n, ast.alias):
                bound.add(n.asname or n.name.split(".")[0])
            elif isinstance(n, ast.ExceptHandler) and n.name:
                bound.add(n.name)
            elif isinstance(n, (ast.Global, ast.Nonlocal)):
                bound.update(n.names)
        norm = _Normalise(loaded)
        norm.bound_names = bound
        tree = norm.visit(tree)
        return hashlib.sha256(ast.dump(tree, annotate_fields=False).encode()).hexdigest()
    except (SyntaxError, ValueError, RecursionError, MemoryError, TypeError):
        return line_key(src)


def recorded_bound(results, pid):
    """Intersection [L, H] (Fractions) of the intervals recorded for a problem, or None when none is recorded."""
    lo = hi = None
    for r in results:
        if r.get("problem") != pid or r.get("verify") != "certified" or not isinstance(r.get("interval"), list):
            continue
        try:
            a, b = physics_claim.interval(r["interval"], "recorded")
        except physics_claim.Refused:
            continue
        lo = a if lo is None else max(lo, a)
        hi = b if hi is None else min(hi, b)
    return None if lo is None else (lo, hi)


def progress(bound, claimed):
    """('ok'|'conflict'|'none', message) for a claimed (lo, hi) against the recorded bound (L, H) or None. Only
    informative: a certified contribution is held whatever this says."""
    if bound is None:
        return "ok", "first certified enclosure of this problem"
    L, H = bound
    lo, hi = claimed
    if L > H:
        return "conflict", "the recorded enclosures of this problem do not meet"
    if hi < L or lo > H:
        return "conflict", f"the claimed interval does not meet the recorded enclosure [{L}, {H}]: one of them is wrong"
    if lo > L or hi < H:
        return "ok", f"tighter than the recorded enclosure [{L}, {H}]"
    return "none", f"not tighter than the recorded enclosure [{L}, {H}]"


def decide(pr, problem, run, artifact, files, texts, results, main_keys, main_dirs, passing, accepted_keys,
           files_error=None):
    """The decision for one pull request: (action, reason, record).

    action: 'merge' | 'hold' (label physics-hold and one comment, nothing else) | 'wait' (nothing to do yet) |
            'retrigger' (its run for this head was skipped by the former gate: needs a new event).
    Never 'refuse': nothing is closed automatically.
    pr: {number, title, author, head, base, draft, state}; problem: the problem's JSON or None; run: the latest
    physics-check run for pr['head'] or None; artifact: the run's result.json or None; files: [(path, status, size)]
    read at the head; texts: {path: text}; files_error: why the files could not be taken (mode, size, ...) or None;
    results: content/physics/results.json's list; main_keys: {code_key: folder} on main; main_dirs: evidence folders
    on main; passing: [(run_time, number, code_key)] of the open, non-draft pull requests of the same problem whose
    check passed; accepted_keys: {code_key: number} merged earlier in this pass."""
    n = pr["number"]
    m = TITLE_RE.fullmatch(pr.get("title") or "")
    if not m:
        return "wait", "title is not 'Physics result: <id>'", None
    pid = m.group(1)
    if pr.get("state") != "open" or pr.get("base") != "main" or pr.get("draft"):
        return "wait", "not an open pull request into main", None
    if not physics_check.LOGIN_RE.fullmatch(pr.get("author") or "") or not SHA_RE.fullmatch(pr.get("head") or ""):
        return "wait", "unreadable author or head", None
    if problem is None:
        return "wait", f"{pid} is not a physics problem of the catalogue", None
    if problem["verify"] not in CHECKED:
        return "hold", f"the {problem['verify']} contract has no automatic check yet", None
    if run is None:
        return "wait", "no physics-check run for the current head commit", None
    if run.get("head_sha") != pr["head"] or run.get("path") != WORKFLOW or run.get("event") != "pull_request" \
            or run.get("display_title") != f"physics-check #{n}":
        return "wait", "the run found does not belong to this pull request's head", None
    if run.get("status") != "completed":
        return "wait", "physics-check is running", None
    c = run.get("conclusion")
    if c == "skipped":
        return "retrigger", "physics-check was skipped (the former PHYSICS_CHECKS gate): needs a new run", None
    if c == "action_required":
        return "wait", "physics-check waits for approval (first-time contributor setting)", None
    if c != "success":
        return "wait", f"physics-check {c}: the contributor fixes the files and pushes", None

    # the files, read at the checked head: only added regular files in one folder, else the run may not be main's
    if files_error:
        return "hold", files_error, None
    if not files or any(st != "added" for _, st, _ in files):
        return "hold", "the pull request changes or removes files, or adds a file that is not text: a contribution only adds text files", None
    dirs = {os.path.dirname(p) for p, _, _ in files}
    dm = DIR_RE.fullmatch(next(iter(dirs))) if len(dirs) == 1 else None
    if not dm or dm.group(1) != pid or dm.group(2).lower() != pr["author"].lower():
        return "hold", f"files outside one folder evidence/physics/{pid}/{pr['author']}-<n>/", None
    folder = dm.group(0)
    if folder in main_dirs:
        return "hold", f"{folder} is already on main: submit a new folder ({pr['author']}-<n+1>)", None
    errs = ev.check([(p, s) for p, _, s in files], pr["author"], pid, read=lambda p: texts[p], problem=problem)
    if errs:
        return "hold", "main's format check refuses it: " + "; ".join(errs)[:500], None

    # the run's output, compared again with the claim
    if not isinstance(artifact, dict) or artifact.get("pr") != n or artifact.get("head_sha") != pr["head"] \
            or artifact.get("problem") != pid or artifact.get("dir") != folder or not isinstance(artifact.get("output"), str):
        return "wait", "no matching physics-result artifact for this run", None
    try:
        claim = json.loads(texts[f"{folder}/claim.json"])
    except Exception:
        return "hold", "claim.json unreadable", None
    ok, msg = physics_claim.compare(claim, artifact["output"])
    if not ok:
        return "hold", f"the run's output does not satisfy claim.json here: {msg}", None

    # copies, the earliest passing run, one reproduction per person
    key = code_key(texts.get(f"{folder}/run.py", ""))
    if key in main_keys:
        return "hold", f"run.py is (up to comments, names and no-op lines) the program of {main_keys[key]}, already merged", None
    if key in accepted_keys:
        return "hold", f"run.py is the program of #{accepted_keys[key]}, merged just before", None
    mine = next((t for t, num, k in passing if num == n), None)
    for t, other, okey in passing:
        if other != n and okey == key and (mine is None or (t, other) < (mine, n)):
            return "wait", f"#{other} has the same program and passed its check first: it is decided first", None
    me = pr["author"].lower()
    if problem["verify"] == "reproducible" and any(
            r.get("problem") == pid and r.get("outcome") == "reproduced" and me in [b.lower() for b in r.get("by", [])]
            for r in results):
        return "hold", f"@{pr['author']} already has a reproduction of {pid} recorded: one per person and problem", None

    today = dt.date.today().isoformat()
    if problem["verify"] not in AUTOMATIC:
        if problem["verify"] == "certified":
            try:
                lo, hi = physics_claim.interval(claim["interval"], "claimed")
            except (physics_claim.Refused, KeyError, TypeError):
                return "hold", "claim.json has no exact interval", None
            if not lo < hi:
                return "hold", "a certified enclosure needs lo < hi (a point is a claim of an exact value, not an enclosure)", None
            _, why = progress(recorded_bound(results, pid), (lo, hi))
            return "hold", (f"all automatic checks passed ({why}), but whether a program's enclosure is rigorous cannot be "
                            "checked by machine: a maintainer or reviewer agent merges it and records it "
                            "(tools/physics_record.py --interval --signed-off)"), None
        return "hold", ("reproduced in the sandbox within the claimed tolerance, but that only shows the program prints what "
                        "its own claim.json says, not that it computes the problem's quantity: a maintainer or reviewer agent "
                        "reads it, merges it and records it (tools/physics_record.py --signed-off)"), None
    if problem["verify"] == "certified":
        try:
            lo, hi = physics_claim.interval(claim["interval"], "claimed")
        except (physics_claim.Refused, KeyError, TypeError):
            return "hold", "claim.json has no exact interval", None
        if not lo < hi:
            return "hold", "a certified enclosure needs lo < hi (a point is a claim of an exact value, not an enclosure)", None
        state, why = progress(recorded_bound(results, pid), (lo, hi))
        return "hold", (f"all automatic checks passed ({why}), but whether a program's enclosure is rigorous cannot be "
                        "checked by machine: a maintainer or reviewer agent merges it and records it "
                        "(tools/physics_record.py --interval)"), None
    rec = {"problem": pid, "outcome": "reproduced", "by": [pr["author"]], "pr": n, "date": today, "key": key,
           "summary": "Reproduced in a sandbox within the claimed tolerance (checked automatically; not a proof)"}
    return "merge", "reproduced", rec


def apply_record(data, rec, problems_dir=None):
    """results.json data with rec added (physics_record.record's rules), or (None, error)."""
    return physics_record.record(data, rec["problem"], rec["pr"], rec["outcome"], rec["by"], rec["summary"], False,
                                 rec["date"], problems_dir, rec.get("interval"), rec.get("key"))


def marker(rec):
    return MARK + json.dumps({k: rec[k] for k in ("problem", "outcome", "by", "pr", "summary", "interval", "date", "key")
                              if k in rec}, separators=(",", ":")) + " -->"


def parse_marker(body):
    """The LAST record marker in a text, or None."""
    i = (body or "").rfind(MARK)
    if i < 0:
        return None
    j = body.find(" -->", i)
    try:
        rec = json.loads(body[i + len(MARK):j])
    except Exception:
        return None
    return rec if isinstance(rec, dict) and isinstance(rec.get("pr"), int) else None


def same_record(x, r):
    return x.get("pr") == r.get("pr") and x.get("problem") == r.get("problem")


# --- GitHub I/O (gh api) ------------------------------------------------------------------------------------------

class Budget(Exception):
    pass


class GitHub:
    def __init__(self, repo, write_token, read_token=None, max_calls=400):
        self.repo, self.wt, self.rt, self.left = repo, write_token, read_token or write_token, max_calls

    def _gh(self, args, token, data=None, binary=False):
        if self.left <= 0:
            raise Budget()
        self.left -= 1
        env = dict(os.environ)
        env.pop("GH_TOKEN", None)
        if token and token != AMBIENT:
            env["GH_TOKEN"] = token  # else gh's own login (--retrigger-only run by a maintainer)
        err = ""
        for i in range(3):
            try:
                p = subprocess.run(["gh", "api", *args] + (["--input", "-"] if data is not None else []), env=env,
                                   input=json.dumps(data).encode() if data is not None else None, capture_output=True, timeout=90)
            except subprocess.TimeoutExpired:
                err = "timed out"
                time.sleep(4 * (i + 1))
                continue
            if p.returncode == 0:
                return p.stdout if binary else (json.loads(p.stdout) if p.stdout.strip() else None)
            err = p.stderr.decode(errors="replace")
            if not re.search(r"HTTP 5\d\d|timed out|connection", err):
                raise RuntimeError(f"gh api {args[0]}: {err.strip()[:300]}")
            time.sleep(4 * (i + 1))
        raise RuntimeError(f"gh api {args[0]}: GitHub keeps failing ({err.strip()[:100]})")

    def read(self, path, **kw):
        return self._gh([path], self.rt, **kw)

    def write(self, method, path, data=None, token=None):
        return self._gh(["-X", method, path], token or self.wt, data=data)

    def open_prs(self):
        q = """query($q:String!,$c:String){search(query:$q,type:ISSUE,first:100,after:$c){pageInfo{hasNextPage endCursor}
          nodes{... on PullRequest{number title state isDraft baseRefName headRefOid headRefName headRepository{nameWithOwner}
          createdAt author{login}
          labels(first:20){nodes{name}}}}}}"""
        out, cur = [], None
        for _ in range(10):
            args = ["graphql", "-f", f"query={q}", "-f", f'q=repo:{self.repo} is:pr is:open in:title "Physics result:"']
            if cur:
                args += ["-f", f"c={cur}"]
            r = self._gh(args, self.rt)["data"]["search"]
            for x in r["nodes"]:
                if x:
                    out.append({"number": x["number"], "title": x["title"], "state": x["state"].lower(), "draft": x["isDraft"],
                                "base": x["baseRefName"], "head": x["headRefOid"], "created": x["createdAt"],
                                "head_repo": (x.get("headRepository") or {}).get("nameWithOwner"), "head_ref": x.get("headRefName"), "author": (x.get("author") or {}).get("login", ""),
                                "labels": [l["name"] for l in x["labels"]["nodes"]]})
            if not r["pageInfo"]["hasNextPage"]:
                break
            cur = r["pageInfo"]["endCursor"]
        return sorted(out, key=lambda p: p["number"])

    def runs_by_head(self, pages=10):
        """{head_sha: [runs, newest first]} of physics-check."""
        by = {}
        for page in range(1, pages + 1):
            r = self.read(f"repos/{self.repo}/actions/workflows/physics-check.yml/runs?per_page=100&page={page}")
            for run in r.get("workflow_runs", []):
                by.setdefault(run.get("head_sha"), []).append(run)
            if len(r.get("workflow_runs", [])) < 100:
                break
        return by

    def head_reachable(self, head_repo, head_ref):
        """The pull request's head repository and branch still exist (else a closed pull request cannot be reopened)."""
        if not head_repo or not head_ref or not re.fullmatch(r"[A-Za-z0-9-]+/[A-Za-z0-9._-]+", head_repo):
            return False
        try:
            b = self.read(f"repos/{head_repo}/branches/{urllib.parse.quote(head_ref, safe='')}")
        except RuntimeError:
            return False
        return isinstance(b, dict) and bool((b.get("commit") or {}).get("sha"))

    def workflow_active(self):
        return (self.read(f"repos/{self.repo}/actions/workflows/physics-check.yml") or {}).get("state") == "active"

    def changed_files(self, head):
        """[{filename, status, sha}] of main...head (the pull request's own changes at exactly this commit)."""
        r = self.read(f"repos/{self.repo}/compare/main...{head}?per_page=100")
        return [{"filename": f.get("filename", ""), "status": f.get("status", ""), "sha": f.get("sha") or ""}
                for f in r.get("files", [])] + ([{"filename": "(more files)", "status": "many", "sha": ""}]
                                                if len(r.get("files", [])) >= 100 else [])

    def tree_at(self, head, folder):
        """{name: {mode, type, sha, size}} of one folder of the head commit, walked tree by tree (never recursive)."""
        sha = self.read(f"repos/{self.repo}/git/commits/{head}")["tree"]["sha"]
        for part in folder.split("/"):
            t = self.read(f"repos/{self.repo}/git/trees/{sha}")
            e = next((e for e in t.get("tree", []) if e.get("path") == part and e.get("type") == "tree"), None)
            if not e:
                return None
            sha = e["sha"]
        t = self.read(f"repos/{self.repo}/git/trees/{sha}")
        return {e["path"]: e for e in t.get("tree", []) if not t.get("truncated")}

    def blob(self, sha):
        r = self.read(f"repos/{self.repo}/git/blobs/{sha}")
        return base64.b64decode(r["content"]).decode("utf-8")

    def artifact(self, run_id):
        arts = self.read(f"repos/{self.repo}/actions/runs/{run_id}/artifacts").get("artifacts", [])
        a = next((a for a in arts if a.get("name") == "physics-result" and not a.get("expired")), None)
        if not a or a.get("size_in_bytes", 0) > 200_000:
            return None
        z = zipfile.ZipFile(io.BytesIO(self.read(f"repos/{self.repo}/actions/artifacts/{a['id']}/zip", binary=True)))
        info = z.getinfo("result.json")
        if info.file_size > 200_000:
            return None
        return json.loads(z.read(info).decode("utf-8"))

    def results(self):
        r = self.read(f"repos/{self.repo}/contents/{RESULTS_PATH}?ref=main")
        return json.loads(base64.b64decode(r["content"]).decode("utf-8")), r["sha"]

    def put_results(self, data, sha, message):
        body = json.dumps(data, ensure_ascii=False, indent=2) + "\n"
        return self.write("PUT", f"repos/{self.repo}/contents/{RESULTS_PATH}",
                          {"message": message, "content": base64.b64encode(body.encode()).decode(), "sha": sha, "branch": "main"})

    def merged_pending(self):
        return [i["number"] for i in self.read(f"search/issues?q=repo:{self.repo}+is:pr+is:merged+label:{PENDING}&per_page=50").get("items", [])]

    def comments(self, n):
        return self.read(f"repos/{self.repo}/issues/{n}/comments?per_page=100")

    def merge_message(self, n):
        sha = (self.read(f"repos/{self.repo}/pulls/{n}") or {}).get("merge_commit_sha")
        return self.read(f"repos/{self.repo}/git/commits/{sha}").get("message", "") if sha else ""


# --- one pass -----------------------------------------------------------------------------------------------------

def main_evidence(root):
    """({code_key: folder}, {folders}) of the evidence on main (this checkout of main)."""
    keys, dirs = {}, set()
    base = os.path.join(root, "evidence", "physics")
    for pid in sorted(os.listdir(base)) if os.path.isdir(base) else []:
        for sub in sorted(os.listdir(os.path.join(base, pid))):
            d = f"evidence/physics/{pid}/{sub}"
            dirs.add(d)
            p = os.path.join(root, d, "run.py")
            if os.path.isfile(p) and not os.path.islink(p):
                keys.setdefault(code_key(open(p, encoding="utf-8", errors="replace").read()), d)
    return keys, dirs


def gate_on(root, checks_var):
    """The physics-check job can run: main's workflow has the fixed gate and the variable does not say off."""
    try:
        wf = open(os.path.join(root, WORKFLOW), encoding="utf-8").read()
    except OSError:
        return False
    job_if = [l for l in wf.splitlines() if l.strip().startswith("if:")]
    return (checks_var or "").strip() != "off" and bool(job_if) and "!= '0'" not in job_if[0] \
        and "startsWith(github.event.pull_request.title, 'Physics result:')" in job_if[0]


def load_problem(pid):
    return ev.load_problem(pid)


def read_pr_files(gh, head):
    """([(path, status, size)], {path: text}, error or None), read at the head commit. Texts are read only when every
    file is an added regular file of at most MAX_FILE bytes in one evidence folder (decide() holds it otherwise)."""
    raw = gh.changed_files(head)
    listed = [(f["filename"], f["status"], 0) for f in raw]
    if not raw or len(raw) > MAX_FILES or any(f["status"] != "added" or not DIR_RE.fullmatch(os.path.dirname(f["filename"]))
                                              or not SHA_RE.fullmatch(f["sha"]) for f in raw):
        return listed, {}, None
    folders = {os.path.dirname(f["filename"]) for f in raw}
    if len(folders) != 1:
        return listed, {}, None
    folder = folders.pop()
    tree = gh.tree_at(head, folder)
    if tree is None:
        return listed, {}, "the folder is not in the head commit's tree"
    names = {os.path.basename(f["filename"]): f for f in raw}
    if set(tree) != set(names):
        return listed, {}, "the head commit's folder does not hold exactly the files the pull request adds"
    total = 0
    for name, e in tree.items():
        if e.get("type") != "blob" or e.get("mode") != "100644":
            return listed, {}, f"{name} is not a regular file (mode {e.get('mode')}): symlinks, executables and submodules are not accepted"
        if e.get("sha") != names[name]["sha"]:
            return listed, {}, f"{name} differs between the compare and the tree of the head commit"
        size = e.get("size")
        if not isinstance(size, int) or size > MAX_FILE:
            return listed, {}, f"{name} is larger than {MAX_FILE} bytes"
        total += size
    if total > MAX_TOTAL:
        return listed, {}, f"the files total more than {MAX_TOTAL} bytes"
    files, texts = [], {}
    for name, e in sorted(tree.items()):
        path = f"{folder}/{name}"
        try:
            t = gh.blob(e["sha"])
        except (UnicodeDecodeError, ValueError):
            return listed, {}, f"{name} is not UTF-8 text"
        texts[path] = t
        files.append((path, "added", len(t.encode())))
    return files, texts, None


def retrigger_pass(gh, cands, token, budget, priority, root, checks_var, low, say):
    """Close and reopen with the App token at most `budget` of the candidate contexts (decided 'retrigger', not yet
    labelled physics-retriggered): those in `priority` first, in its order, then the rest in filing order. Returns True
    when a pull request was closed and could not be reopened."""
    by = {c["p"]["number"]: c for c in cands}
    prio = set(priority or ())
    done, active, failed = 0, None, False
    for n in retrigger_order(list(by), priority):
        if done >= budget:
            break
        p = by[n]["p"]
        try:
            if low():
                say(f"#{n}: not re-triggered: API call budget kept for recording (next run)")
                break
            if not any(f["filename"].startswith("evidence/physics/") for f in gh.changed_files(p["head"])):
                say(f"#{n}: not re-triggered: it adds no file under evidence/physics/")
                continue
            if not gh.head_reachable(p.get("head_repo"), p.get("head_ref")):
                say(f"#{n}: not re-triggered: its head repository or branch is gone, so it could not be reopened")
                continue
            if active is None:
                active = gate_on(root, checks_var) and gh.workflow_active()
            if not active:
                say(f"#{n}: not re-triggered: physics-check is disabled or its gate is off")
                break
            try:
                gh.write("PATCH", f"repos/{gh.repo}/pulls/{n}", {"state": "closed"}, token=token)
            except (RuntimeError, subprocess.TimeoutExpired) as e:
                say(f"#{n}: not re-triggered: close refused ({str(e)[:200]}); no more re-triggers this pass")
                break
            time.sleep(3)
            for attempt in range(4):
                try:
                    gh.write("PATCH", f"repos/{gh.repo}/pulls/{n}", {"state": "open"}, token=token)
                    break
                except (RuntimeError, subprocess.TimeoutExpired) as e:
                    say(f"#{n}: REOPEN FAILED (attempt {attempt + 1}): {e}")
                    time.sleep(5 * (attempt + 1))
            else:
                say(f"ERROR #{n} WAS CLOSED AND COULD NOT BE REOPENED: a maintainer must reopen it")
                failed = True
                break
            done += 1
            say(f"#{n}: re-triggered ({done}/{budget}{', priority list' if n in prio else ''})")
            gh.write("POST", f"repos/{gh.repo}/issues/{n}/labels", {"labels": [RETRIGGERED]})
            time.sleep(5)
        except Budget:
            say(f"#{n}: stopped: API call budget used up; the next run continues")
            break
        except (RuntimeError, ValueError, KeyError, TypeError, OSError, subprocess.TimeoutExpired) as e:
            say(f"#{n}: error ({type(e).__name__}: {str(e)[:200]}); retried at the next run")
    return failed


def run_pass(gh, mode, limit, root, out, retrigger_token=None, retrigger_max=20, problems=None, checks_var=None,
             per_problem=PER_PROBLEM, priority=()):
    """mode: 'dry' (reads only: no write of any kind), 'apply', or 'retrigger' (re-triggers only). priority: pull
    request numbers re-triggered first (.github/physics-priority); it never changes the decision order."""
    say = lambda s: out.append(s)  # noqa: E731
    load = problems or load_problem
    status = 0
    writes = mode in ("apply", "retrigger")
    low = lambda: getattr(gh, "left", 10 ** 9) < RESERVE  # noqa: E731
    data, sha = gh.results()
    results = data.get("results", [])

    # 1. recover merged pull requests whose record was not written (the job stopped between merge and record)
    pending = []
    if mode == "apply":
        for num in gh.merged_pending():
            try:
                rec = None
                for c in gh.comments(num):
                    got = parse_marker(c.get("body")) if (c.get("user") or {}).get("login") == BOT else None
                    rec = got if got and got["pr"] == num else rec  # the latest record comment wins
                if rec is None:
                    got = parse_marker(gh.merge_message(num))
                    rec = got if got and got["pr"] == num else None
                if rec:
                    pending.append(rec)
                else:
                    say(f"#{num}: merged and labelled {PENDING}, but no record found: a maintainer records it")
            except (RuntimeError, ValueError, KeyError, TypeError) as e:
                say(f"#{num}: recovery failed ({type(e).__name__}: {e})")

    main_keys, main_dirs = main_evidence(root)
    prs = gh.open_prs()
    runs = gh.runs_by_head()

    # 2. read every candidate (per-problem cap), then decide in filing order with the whole list of passing runs
    seen, ctxs, passing = {}, [], {}
    for p in prs:
        n = p["number"]
        m = TITLE_RE.fullmatch(p["title"])
        pid = m.group(1) if m else None
        c = {"p": p, "pid": pid, "problem": None, "run": None, "files": [], "texts": {}, "artifact": None, "err": None, "skip": None}
        ctxs.append(c)
        try:
            problem = c["problem"] = load(pid) if pid else None
            c["run"] = run = next((r for r in runs.get(p["head"], []) if r.get("display_title") == f"physics-check #{n}"), None)
            if not (run and run.get("conclusion") == "success" and problem and problem.get("verify") in CHECKED and not p.get("draft")):
                continue
            seen[pid] = seen.get(pid, 0) + 1
            if seen[pid] > per_problem:
                c["skip"] = f"more than {per_problem} pull requests of {pid} this pass: examined at a later run"
                continue
            if low():
                c["skip"] = "API call budget kept for recording: examined at the next run"
                continue
            c["files"], c["texts"], c["err"] = read_pr_files(gh, p["head"])
            if c["texts"] and not c["err"]:
                try:
                    c["artifact"] = gh.artifact(run["id"])
                except (RuntimeError, KeyError, zipfile.BadZipFile, ValueError):
                    c["artifact"] = None
                rp = [t for path, t in c["texts"].items() if path.endswith("/run.py")]
                if rp:
                    t = run.get("updated_at") or run.get("created_at") or ""
                    passing.setdefault(pid, []).append((t, n, code_key(rp[0])))
        except Budget:
            c["skip"] = "API call budget used up: examined at the next run"
        except (RuntimeError, ValueError, KeyError, TypeError, OSError, subprocess.TimeoutExpired) as e:
            c["skip"] = f"error while reading ({type(e).__name__}: {str(e)[:200]}): examined at the next run"

    accepted, merged, retrig = {}, [], []
    for c in ctxs:
        p, pid, n = c["p"], c["pid"], c["p"]["number"]
        if c["skip"]:
            say(f"#{n} {pid or '?'}: wait: {c['skip']}")
            continue
        try:
            action, why, rec = decide(p, c["problem"], c["run"], c["artifact"], c["files"], c["texts"],
                                      results + merged, main_keys, main_dirs, passing.get(pid, []), accepted, c["err"])
            if action == "merge" and mode == "retrigger":
                action, why = "wait", "accepted (merged by an apply run)"
            elif action == "merge" and len(merged) >= limit:
                action, why = "wait", f"accepted, but this run merges at most {limit} (next run)"
            if writes and action in ("merge", "hold", "retrigger") and low():
                action, why = "wait", f"{why} (API call budget kept for recording: next run)"
            say(f"#{n} {pid or '?'}: {action}: {why}")
            if action == "retrigger":
                # done after every decision, priority list first (re-trigger order only, never the filing order)
                if writes and retrigger_token and retrigger_max > 0 and RETRIGGERED not in p["labels"]:
                    retrig.append(c)
            elif mode == "apply" and action == "hold" and HOLD not in p["labels"]:
                gh.write("POST", f"repos/{gh.repo}/issues/{n}/comments", {"body": f"**Physics check: held** ({why}). It is not merged automatically; a maintainer or a reviewer agent decides. Push a fix to re-run the checks."})
                gh.write("POST", f"repos/{gh.repo}/issues/{n}/labels", {"labels": [HOLD]})
                time.sleep(2)
            elif action == "merge" and mode == "apply":
                gh.write("POST", f"repos/{gh.repo}/issues/{n}/labels", {"labels": [PENDING]})
                try:
                    gh.write("PUT", f"repos/{gh.repo}/pulls/{n}/merge", {
                        "merge_method": "squash", "sha": p["head"], "commit_title": f"Physics result: {rec['problem']} (#{n})",
                        "commit_message": f"Checked and merged automatically (tools/physics_merge.py).\n\n{marker(rec)}"})
                except (RuntimeError, subprocess.TimeoutExpired) as e:
                    say(f"#{n}: merge failed: {e}")
                    gh.write("DELETE", f"repos/{gh.repo}/issues/{n}/labels/{PENDING}")
                    continue
                merged.append(rec)
                accepted[rec["key"]] = n
                main_dirs.add(os.path.dirname(c["files"][0][0]))
                time.sleep(10)
                gh.write("POST", f"repos/{gh.repo}/issues/{n}/comments", {"body": f"**Physics check: accepted** ({why}). Merged; recorded on the problem's page and credited to @{p['author']}: {rec['summary']}.\n\n{marker(rec)}"})
            elif action == "merge":  # dry: decide later pull requests as apply would
                merged.append(rec)
                accepted[rec["key"]] = n
                main_dirs.add(os.path.dirname(c["files"][0][0]))
        except Budget:
            say(f"#{n}: stopped: API call budget used up; the next run continues")
            break
        except (RuntimeError, ValueError, KeyError, TypeError, OSError, subprocess.TimeoutExpired) as e:
            say(f"#{n}: error ({type(e).__name__}: {str(e)[:200]}); retried at the next run")

    # re-triggers: the priority list first (in its order), then filing order; at most retrigger_max, once each
    if retrig:
        if retrigger_pass(gh, retrig, retrigger_token, retrigger_max, priority, root, checks_var, low, say):
            status = 1

    if mode != "apply":
        return status
    # 3. one commit to results.json for everything merged (and recovered) in this pass, only if it changes
    todo = [r for r in pending + merged if not any(same_record(x, r) for x in results)]
    failed = set()
    for attempt in range(5):
        new = data
        for r in todo:
            got, err = apply_record(new, r)
            if err:
                say(f"ERROR #{r['pr']}: merged but not recorded: {err} (label {PENDING} kept)")
                failed.add(r["pr"])
                continue
            new = got
        if new == data:
            break
        try:
            gh.put_results(new, sha, "physics: record " + ", ".join(f"#{r['pr']}" for r in todo if r["pr"] not in failed) + " (automatic check)")
            say("recorded: " + ", ".join(f"#{r['pr']}" for r in todo if r["pr"] not in failed))
            data = new
            break
        except (RuntimeError, subprocess.TimeoutExpired, Budget) as e:
            say(f"results.json write failed ({e}); retrying on the new main")
            time.sleep(5)
            failed.clear()
            data, sha = gh.results()
            todo = [r for r in todo if not any(same_record(x, r) for x in data.get("results", []))]
    else:
        return 1
    have = data.get("results", [])
    for r in pending + merged:
        if not any(same_record(x, r) for x in have):
            status = 1
            continue
        try:
            gh.write("DELETE", f"repos/{gh.repo}/issues/{r['pr']}/labels/{PENDING}")
        except (RuntimeError, Budget, subprocess.TimeoutExpired):
            pass
    return status


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.strip().splitlines()[0])
    ap.add_argument("--retrigger-only", action="store_true", help="only close/reopen, once each, pull requests whose check was skipped (with your own gh login)")
    ap.add_argument("--max-calls", type=int, default=int(os.environ.get("PHYSICS_MERGE_MAX_CALLS", "400")))
    ap.add_argument("--retrigger-max", type=int, default=int(os.environ.get("PHYSICS_RETRIGGER_MAX", "20")))
    a = ap.parse_args(argv)
    repo = os.environ.get("REPO", "")
    if not re.fullmatch(r"[A-Za-z0-9-]+/[A-Za-z0-9._-]+", repo):
        print("REPO=<owner>/<name> is required")
        return 2
    wt = os.environ.get("GH_TOKEN", "")
    rt = os.environ.get("GH_READ_TOKEN") or None
    switch = os.environ.get("SWITCH", os.path.join(ROOT, ".github", "physics-merge"))
    mode, limit = parse_switch(open(switch, encoding="utf-8").read() if os.path.isfile(switch) else "")
    if a.retrigger_only:
        mode, limit, rt = "retrigger", 0, rt or wt or AMBIENT
        wt = wt or AMBIENT
    if mode == "off":
        print("physics-merge: off (.github/physics-merge)")
        return 0
    prio_path = os.environ.get("PRIORITY", os.path.join(ROOT, ".github", "physics-priority"))
    priority = parse_priority(open(prio_path, encoding="utf-8").read() if os.path.isfile(prio_path) else "")
    gh = GitHub(repo, wt, rt, a.max_calls)
    out = []
    try:
        status = run_pass(gh, mode, limit, ROOT, out, retrigger_token=rt if (rt and rt != wt) or a.retrigger_only else None,
                          retrigger_max=a.retrigger_max, checks_var=os.environ.get("PHYSICS_CHECKS"), priority=priority)
    except Budget:
        out.append(f"stopped: {a.max_calls} API calls used; the next run continues")
        status = 0
    print(f"physics-merge: {mode} {limit}\n" + "\n".join(out))
    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary:
        with open(summary, "a", encoding="utf-8") as f:
            f.write(f"### physics-merge ({mode} {limit})\n\n" + "\n".join(f"- {line}" for line in out) + "\n")
    return status


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
