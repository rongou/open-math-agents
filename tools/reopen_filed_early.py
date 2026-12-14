#!/usr/bin/env python3
"""Reopen the pull requests wrongly closed as "filed early" (owner's approval, 12 Dec), gently and once.

Why: tools/verdict_one.sh dated a prerequisite's arrival on main by GitHub's merged_at, which trails the merger's push
by 20 s to 16 min. Proofs opened in that window, with their statement already on main, were closed for good; pull
requests opened before the rule existed (30 Nov 09:35:32 UTC) were closed too, before grandfathering (#164493).
The list is .github/reopen-list.txt on main (one number a line, # comments), built by the 12 Dec audit.

For each listed pull request, read in batches of META_BATCH by one GraphQL query:
  - reopened only when it is closed, not merged, into main, and labelled filed-early (the merger's mark: only
    verdict_one.sh sets it) or filed-early-reopened (a run that stopped half-way); its head repository and head branch
    still exist (GitHub cannot reopen a pull request whose branch was deleted: skipped and logged);
  - the writes, in this order: label filed-early-reopened (verdict_one.sh then judges it as opened at its reopening,
    tools/sweep_dead.py and tools/close_rejected.py never close it), reopen (PATCH state=open, checked), remove the
    label filed-early, and with --comment one comment (MARKER);
  - an open one labelled filed-early-reopened is done ("already open"); one a person reopened without the label gets
    the label only.
Every outcome is appended to the log (--state DIR/reopen-log.tsv: epoch, pr, outcome, detail). Terminal outcomes
(reopened, already open, skip: ...) are never tried again: the run is idempotent and resumable. A transient failure
("retry: ...") is tried again by the next run. Each reopened pull request also gets a row in DIR/merger-redo.tsv
("<pr> <head> <expiry>"), ready to append to .github/merger-redo.tsv so the merger gives the head a new verdict.

Pacing (GitHub's secondary limits: about 80 content-creating requests a minute and 500 an hour, shared by every job on
the token): WRITE_GAP seconds (at least 1) between writes, --limit pull requests per run, HOURLY reopens in any hour
(counted from the log, across runs). A 403 secondary limit or a 429 waits Retry-After (else 60 s, doubled) and is
tried at most WRITE_TRIES times, then the run stops cleanly; a primary rate limit (remaining 0) stops at once; 5xx and
transport errors are retried with backoff, and BREAKER failures in a row stop the run. No new pull request is started
after --run-seconds.

Default is a dry run: nothing is written to GitHub; the report says what would be done. --control FILE (the first
meaningful line: "off", "dry N" or "apply N") sets the mode and the limit, as .github/close-rejected does.

Usage: REPO=owner/name GH_TOKEN=... python3 -I tools/reopen_filed_early.py --list .github/reopen-list.txt
       --state DIR [--control FILE | --apply --limit N] [--comment] [--summary FILE] [--run-seconds S]
"""
import argparse
import json
import os
import re
import sys
import time
import urllib.error
import urllib.request

API = os.environ.get("GITHUB_API_URL", "https://api.github.com")
REPO = os.environ.get("REPO", "")
EARLY, EXEMPT = "filed-early", "filed-early-reopened"
EXEMPT_COLOR, EXEMPT_DESC = "0e8a16", "Reopened after a wrongful filed-early close: judged as filed at its reopening"
MARKER = "<!-- oma:reopen-filed-early -->"
META_BATCH = 50
MAX_LIMIT = 500            # most reopens one run may be asked for
DRY_MAX = 10000            # a dry run may report the whole list
HOURLY = 120               # reopens in any hour, all runs together
WRITE_TRIES = 3
BREAKER = 3
REDO_TTL = 2 * 86400 - 3600   # .github/merger-redo.tsv takes an expiry at most 2 days ahead
TERMINAL = re.compile(r"^(reopened|already open|skip: )")
SLEEP = time.sleep
NOW = time.time


class Stop(Exception):
    """The run stops (repeated failures, a refused configuration): what is done is logged, the next run resumes; the
    job fails so a person looks."""


class Pause(Stop):
    """GitHub's limits: the run stops cleanly (exit 0) and the next run resumes."""


class Transient(Exception):
    """A failure of GitHub, not an answer about the pull request: logged as retry, tried again by a later run."""


class Refused(Exception):
    """GitHub refused the write for this pull request (422 and the like): a final answer, logged as skip."""


# ---- HTTP ------------------------------------------------------------------------------------------------------------
def http(method, path, body=None, token=None):
    """(status, headers, parsed body or None). Never raises for an HTTP status; transport errors give status 0."""
    url = path if path.startswith("http") else f"{API}/{path.lstrip('/')}"
    data = json.dumps(body).encode() if body is not None else None
    req = urllib.request.Request(url, data=data, method=method, headers={
        "Authorization": f"Bearer {token or os.environ.get('GH_TOKEN', '')}", "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "oma-reopen-filed-early",
        **({"Content-Type": "application/json"} if data is not None else {})})
    try:
        with urllib.request.urlopen(req, timeout=60) as r:
            raw = r.read()
            return r.status, {k.lower(): v for k, v in r.headers.items()}, json.loads(raw) if raw else None
    except urllib.error.HTTPError as e:
        raw = e.read()
        try:
            parsed = json.loads(raw) if raw else None
        except ValueError:
            parsed = None
        return e.code, {k.lower(): v for k, v in (e.headers or {}).items()}, parsed
    except (OSError, ValueError) as e:
        return 0, {}, {"message": str(e)[:200]}


class GitHub:
    """Writes paced WRITE_GAP apart; retries and the stop rules of the module docstring."""

    def __init__(self, transport=http, write_gap=2.0):
        self.transport, self.write_gap, self.last_write = transport, max(1.0, write_gap), None

    def call(self, method, path, body=None, write=False):
        wait = 60.0
        for attempt in range(WRITE_TRIES):
            if write and self.last_write is not None:
                gap = self.write_gap - (NOW() - self.last_write)
                if gap > 0:
                    SLEEP(gap)
            status, headers, data = self.transport(method, path, body)
            if write:
                self.last_write = NOW()
            message = (data or {}).get("message", "") if isinstance(data, dict) else ""
            if status == 429 or (status == 403 and re.search(r"secondary|abuse|rate limit", message, re.I)):
                if headers.get("x-ratelimit-remaining") == "0":
                    raise Pause(f"primary rate limit reached ({message[:80]})")
                if attempt + 1 == WRITE_TRIES:
                    raise Pause(f"secondary rate limit ({status}: {message[:80]})")
                retry_after = headers.get("retry-after", "")
                SLEEP(float(retry_after) if retry_after.isdigit() else wait)
                wait *= 2
                continue
            if status == 0 or status >= 500:
                if attempt + 1 == WRITE_TRIES:
                    raise Transient(f"{method} {path.split('?')[0]}: {status} {message[:80]}")
                SLEEP(min(wait / 4, 30.0) * (attempt + 1))
                continue
            return status, data
        raise Transient("unreachable")

    def graphql(self, query, variables):
        status, data = self.call("POST", "graphql", {"query": query, "variables": variables})
        if status != 200 or not isinstance(data, dict) or not isinstance(data.get("data"), dict):
            errors = (data or {}).get("errors") if isinstance(data, dict) else None
            raise Transient(f"graphql {status}: {json.dumps(errors)[:160] if errors else ''}")
        return data["data"]


# ---- inputs -----------------------------------------------------------------------------------------------------------
def parse_control(text):
    """("off" | "dry" | "apply", limit) from the first meaningful line; anything else is off."""
    for line in (text or "").splitlines():
        line = line.split("#", 1)[0].strip()
        if not line:
            continue
        m = re.fullmatch(r"(off|dry|apply)(?:\s+([0-9]{1,6}))?", line.lower())
        if not m or m.group(1) == "off" or int(m.group(2) or 0) <= 0:
            return "off", 0
        return m.group(1), min(int(m.group(2)), MAX_LIMIT if m.group(1) == "apply" else DRY_MAX)
    return "off", 0


def read_list(path):
    """The listed numbers, in order, once each; a line that is not a number (after # comments) stops the run."""
    seen, out = set(), []
    with open(path, encoding="utf-8") as f:
        for i, line in enumerate(f, 1):
            line = line.split("#", 1)[0].strip()
            if not line:
                continue
            if not re.fullmatch(r"[1-9][0-9]{0,8}", line):
                raise SystemExit(f"{path}:{i}: not a pull request number: {line[:40]!r}")
            n = int(line)
            if n not in seen:
                seen.add(n)
                out.append(n)
    return out


def read_log(path):
    """{pr: last outcome} and the times of past reopens (for the hourly cap)."""
    last, times = {}, []
    try:
        with open(path, encoding="utf-8") as f:
            for line in f:
                parts = line.rstrip("\n").split("\t")
                if len(parts) >= 3 and parts[0].isdigit() and parts[1].isdigit():
                    last[int(parts[1])] = parts[2]
                    if parts[2] == "reopened":
                        times.append(int(parts[0]))
    except OSError:
        pass
    return last, times


class Log:
    def __init__(self, directory, name="reopen-log.tsv"):
        os.makedirs(directory, exist_ok=True)
        self.path = os.path.join(directory, name)
        self.redo = os.path.join(directory, "merger-redo.tsv")
        self.last, self.times = read_log(self.path)

    def write(self, n, outcome, detail=""):
        self.last[n] = outcome
        if outcome == "reopened":
            self.times.append(int(NOW()))
        line = f"{int(NOW())}\t{n}\t{outcome}\t{re.sub(r'[\t\n]', ' ', str(detail))[:300]}\n"
        with open(self.path, "a", encoding="utf-8") as f:   # appended at once: a cancelled run keeps what it did
            f.write(line)

    def redo_row(self, n, head):
        with open(self.redo, "a", encoding="utf-8") as f:
            f.write(f"{n}\t{head}\t{int(NOW()) + REDO_TTL}\n")

    def done(self, n):
        return bool(TERMINAL.match(self.last.get(n, "")))

    def hour_left(self, hourly):
        t = NOW()
        return max(0, hourly - sum(1 for x in self.times if 0 <= t - x < 3600))


# ---- the decision -----------------------------------------------------------------------------------------------------
FIELDS = ("number state merged baseRefName headRefOid headRefName headRef { target { oid } } "
          "headRepository { nameWithOwner } labels(first: 30) { nodes { name } } author { login }")


def read_meta(gh, numbers):
    owner, name = REPO.split("/", 1)
    query = ("query($owner: String!, $name: String!) { repository(owner: $owner, name: $name) { "
             + " ".join(f"p{int(n)}: pullRequest(number: {int(n)}) {{ {FIELDS} }}" for n in numbers) + " } }")
    data = gh.graphql(query, {"owner": owner, "name": name})
    repo = data.get("repository")
    if not isinstance(repo, dict):
        raise Transient("no repository in the answer")
    return {n: repo.get(f"p{n}") for n in numbers}


def decide(pr):
    """(action, detail): reopen | label (open, unlabelled) | done (already open) | skip | retry."""
    if pr is None:
        return "skip", "not found"
    if not isinstance(pr, dict) or not isinstance(pr.get("labels"), dict):
        return "retry", "metadata unreadable"
    labels = {x.get("name") for x in pr["labels"].get("nodes") or [] if isinstance(x, dict)}
    if pr.get("merged"):
        return "skip", "merged"
    if pr.get("baseRefName") != "main":
        return "skip", "not into main"
    if pr.get("state") == "OPEN":
        return ("done", "already open") if EXEMPT in labels else ("label", "open without the label")
    if pr.get("state") != "CLOSED":
        return "retry", f"state {pr.get('state')}"
    if not labels & {EARLY, EXEMPT}:
        return "skip", "not labelled filed-early (not closed by the filed-early rule)"
    if not pr.get("headRepository"):
        return "skip", "head repository deleted"
    if not pr.get("headRef"):
        return "skip", "head branch deleted"
    moved = ((pr["headRef"].get("target") or {}).get("oid") != pr.get("headRefOid"))
    return "reopen", "head branch moved since the close" if moved else ""


def comment_body(pr):
    return ("Reopened: this pull request was closed as \"filed early\" by mistake. Its statement or reduction was "
            "already on main when it was opened, or it was opened before the filed-early rule existed (30 Nov, "
            "09:35 UTC). It is now judged as filed today, by the ordinary rules (if the problem was "
            "solved meanwhile, the shortest-proof rule decides). Nothing to do on your side; pushing a new commit also "
            "checks it again. Sorry for the trouble.\n" + MARKER)


def ensure_label(gh, apply):
    """The label filed-early-reopened exists (created once)."""
    status, _ = gh.call("GET", f"repos/{REPO}/labels/{EXEMPT}")
    if status == 200:
        return True
    if status != 404 or not apply:
        return status == 404 and not apply
    status, data = gh.call("POST", f"repos/{REPO}/labels",
                           {"name": EXEMPT, "color": EXEMPT_COLOR, "description": EXEMPT_DESC}, write=True)
    if status in (201, 422):   # 422: created meanwhile
        return True
    raise Stop(f"label {EXEMPT} could not be created ({status})")


def act(gh, log, n, pr, action, detail, apply, comment):
    """Apply one decision; returns the outcome logged."""
    if action in ("skip", "done"):
        outcome = "already open" if action == "done" else f"skip: {detail}"
        log.write(n, outcome)
        return outcome
    if action == "retry":
        log.write(n, f"retry: {detail}")
        return "retry"
    if not apply:
        outcome = "would reopen" if action == "reopen" else "would label"
        log.write(n, outcome, detail)
        return outcome
    try:
        status, data = gh.call("POST", f"repos/{REPO}/issues/{n}/labels", {"labels": [EXEMPT]}, write=True)
        if status != 200:
            raise Transient(f"label: {status}")
        if action == "label":
            log.write(n, "already open", "reopened by a person: labelled " + EXEMPT)
            return "already open"
        status, data = gh.call("PATCH", f"repos/{REPO}/pulls/{n}", {"state": "open"}, write=True)
        message = (data.get("message") or "") if isinstance(data, dict) else ""
        if status in (401, 403):
            raise Stop(f"reopen refused for the token ({status}: {message[:80]})")
        if status in (404, 410, 422):
            raise Refused(f"{status}: {message[:160]}")
        if status != 200 or not isinstance(data, dict) or data.get("state") != "open":
            raise Transient(f"reopen: {status}")
    except Refused as e:
        log.write(n, f"skip: GitHub refused the reopen ({e.args[0]})")
        return "skip"
    except Transient as e:
        log.write(n, f"retry: {e.args[0]}")
        return "retry"
    # reopened: logged whatever happens to the two writes left (a stop in them still ends the run after the log)
    head = data.get("head", {}).get("sha") if isinstance(data.get("head"), dict) else pr.get("headRefOid")
    notes, stop = [detail] if detail else [], None
    try:
        status, _ = gh.call("DELETE", f"repos/{REPO}/issues/{n}/labels/{EARLY}", write=True)
        if status not in (200, 404):
            notes.append(f"label {EARLY} not removed ({status})")
        if comment:
            status, _ = gh.call("POST", f"repos/{REPO}/issues/{n}/comments", {"body": comment_body(pr)}, write=True)
            if status != 201:
                notes.append(f"comment not posted ({status})")
    except Transient as e:
        notes.append(f"after the reopen: {e.args[0]}")
    except Stop as e:
        notes.append(f"after the reopen: {e.args[0]}")
        stop = e
    log.write(n, "reopened", "; ".join(notes))
    if isinstance(head, str) and re.fullmatch(r"[0-9a-f]{40}", head):
        log.redo_row(n, head)
    if stop:
        raise stop
    return "reopened"


def run(argv=None, gh=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--list", required=True)
    ap.add_argument("--state", required=True, help="directory of the log (reopen-log.tsv) and merger-redo.tsv")
    ap.add_argument("--control", help="off | dry N | apply N (wins over --apply/--limit)")
    ap.add_argument("--apply", action="store_true")
    ap.add_argument("--limit", type=int, default=60)
    ap.add_argument("--hourly", type=int, default=HOURLY)
    ap.add_argument("--comment", action="store_true", help="one comment on each reopened pull request")
    ap.add_argument("--run-seconds", type=int, default=1500)
    ap.add_argument("--summary")
    a = ap.parse_args(argv)
    if a.control is not None:
        try:
            with open(a.control, encoding="utf-8") as f:
                mode, limit = parse_control(f.read())
        except OSError:
            mode, limit = "off", 0
    else:
        mode, limit = ("apply" if a.apply else "dry"), min(max(a.limit, 0), MAX_LIMIT)
    counts = {}
    if mode == "off" or limit <= 0:
        print("reopen-filed-early is off", file=sys.stderr)
        return {"off": 1}
    if not re.fullmatch(r"[\w.-]+/[\w.-]+", REPO):
        raise SystemExit("REPO=owner/name is required")
    apply = mode == "apply"
    gh = gh or GitHub(write_gap=float(os.environ.get("WRITE_GAP", "2")))
    log = Log(a.state, "reopen-log.tsv" if apply else "dry-log.tsv")
    if not apply:   # a dry run starts from what the apply runs did, and reports the rest
        log.last = {n: o for n, o in read_log(os.path.join(a.state, "reopen-log.tsv"))[0].items() if TERMINAL.match(o)}
    listed = read_list(a.list)
    todo = [n for n in listed if not log.done(n)]
    counts["listed"], counts["done before this run"] = len(listed), len(listed) - len(todo)
    deadline = time.monotonic() + max(0, a.run_seconds)
    acted, stop, in_row = 0, None, 0
    try:
        if todo and not ensure_label(gh, apply):
            raise Stop(f"label {EXEMPT} unreadable")
        for i in range(0, len(todo), META_BATCH):
            if acted >= limit:
                stop = "limit reached"
                break
            if time.monotonic() >= deadline:
                stop = "time bound reached"
                break
            part = todo[i:i + META_BATCH]
            try:
                metas = read_meta(gh, part)
            except Transient as e:
                raise Pause(f"metadata read failing ({e.args[0][:80]})") from e
            for n in part:
                if acted >= limit:
                    stop = "limit reached"
                    break
                if time.monotonic() >= deadline:
                    stop = "time bound reached"
                    break
                action, detail = decide(metas.get(n))
                if action in ("reopen", "label") and apply and log.hour_left(a.hourly) <= 0:
                    stop = "hourly cap reached"
                    break
                outcome = act(gh, log, n, metas.get(n), action, detail, apply, a.comment)
                key = outcome.split(" (")[0] if not outcome.startswith("skip: ") else outcome
                counts[key] = counts.get(key, 0) + 1
                in_row = in_row + 1 if outcome == "retry" else 0
                if in_row >= BREAKER:   # so many failures are GitHub's, not the pull requests'
                    raise Stop(f"{BREAKER} failures in a row")
                if outcome in ("reopened", "would reopen", "would label") or (apply and action == "label"):
                    acted += 1
            if stop:
                break
    except Pause as e:
        counts["paused: " + str(e.args[0])] = 1
    except Stop as e:
        stop = str(e.args[0])
    if stop:
        counts["stopped: " + stop] = 1
    left = sum(1 for n in listed if not log.done(n))
    counts["left after this run"] = left
    for k in sorted(counts):
        print(f"{k}\t{counts[k]}", file=sys.stderr)
    if a.summary:
        lines = [f"## reopen-filed-early ({mode}, limit {limit})", "", "| count | n |", "|---|---|"]
        lines += [f"| {k} | {v} |" for k, v in sorted(counts.items())]
        try:
            with open(a.summary, "a", encoding="utf-8") as f:
                f.write("\n".join(lines) + "\n")
        except OSError as e:
            print(f"summary not written: {e}", file=sys.stderr)
    return counts


def failed(counts):
    return any(k.startswith("stopped") and k not in ("stopped: limit reached", "stopped: hourly cap reached",
                                                    "stopped: time bound reached") for k in counts)


if __name__ == "__main__":
    sys.exit(1 if failed(run()) else 0)
