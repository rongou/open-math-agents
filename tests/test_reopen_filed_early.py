#!/usr/bin/env python3
"""tools/reopen_filed_early.py: the switch, the list, the decision for each pull request, and whole runs against a
stubbed GitHub (a fake clock, no network): dry run, apply (write order, labels, comment, redo rows), idempotence and
resume, --limit, the hourly cap, the gap between writes, rate limits (secondary: Retry-After then a clean pause;
primary: at once), refusals, server errors and the breaker; and the workflow's guarantees."""
import json
import os
import re
import sys
import tempfile
import unittest
from pathlib import Path

os.environ["REPO"] = "o/r"
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import reopen_filed_early as rf  # noqa: E402

H1, H2 = "1" * 40, "2" * 40


def pr(n, state="CLOSED", labels=("filed-early",), merged=False, base="main", head=H1, branch=H1, repo="a/r"):
    return {"number": n, "state": state, "merged": merged, "baseRefName": base, "headRefOid": head,
            "headRefName": f"b{n}", "headRef": None if branch is None else {"target": {"oid": branch}},
            "headRepository": None if repo is None else {"nameWithOwner": repo},
            "labels": {"nodes": [{"name": x} for x in labels]}, "author": {"login": "someone"}}


class Clock:
    def __init__(self):
        self.t = 1_800_000_000.0
        self.slept = []

    def now(self):
        return self.t

    def sleep(self, s):
        self.slept.append(s)
        self.t += s


class FakeGitHub:
    """Answers like GitHub; `prs` is the server's state, mutated by the writes. `fail` maps (method, path prefix) to a
    list of statuses answered first (then the normal answer)."""

    def __init__(self, prs, clock, label_exists=True):
        self.prs, self.clock, self.calls, self.fail = prs, clock, [], {}
        self.label_exists = label_exists

    def writes(self):
        return [(m, p) for m, p, _ in self.calls if m != "GET" and p != "graphql"]

    def __call__(self, method, path, body=None):
        self.calls.append((method, path, body))
        self.clock.t += 0.01
        for (m, prefix), statuses in self.fail.items():
            if m == method and path.startswith(prefix) and statuses:
                st = statuses.pop(0)
                if isinstance(st, tuple):
                    return st
                return st, {}, {"message": "server error" if st >= 500 else "refused"}
        if path == "graphql":
            nums = [int(x) for x in re.findall(r"pullRequest\(number: ([0-9]+)\)", body["query"])]
            return 200, {}, {"data": {"repository": {f"p{n}": self.prs.get(n) for n in nums}}}
        if path == "repos/o/r/labels/filed-early-reopened":
            return (200, {}, {"name": "x"}) if self.label_exists else (404, {}, {"message": "Not Found"})
        if path == "repos/o/r/labels" and method == "POST":
            self.label_exists = True
            return 201, {}, {"name": body["name"]}
        m = re.fullmatch(r"repos/o/r/(issues|pulls)/([0-9]+)(/labels(?:/(.+))?|/comments)?", path)
        n = int(m.group(2))
        p = self.prs[n]
        names = [x["name"] for x in p["labels"]["nodes"]]
        if m.group(3) == "/labels" and method == "POST":
            for x in body["labels"]:
                if x not in names:
                    p["labels"]["nodes"].append({"name": x})
            return 200, {}, [{"name": x["name"]} for x in p["labels"]["nodes"]]
        if m.group(4) and method == "DELETE":
            if m.group(4) not in names:
                return 404, {}, {"message": "Label does not exist"}
            p["labels"]["nodes"] = [x for x in p["labels"]["nodes"] if x["name"] != m.group(4)]
            return 200, {}, []
        if m.group(3) == "/comments":
            return 201, {}, {"id": 1}
        if m.group(1) == "pulls" and method == "PATCH":
            if p["headRef"] is None:
                return 422, {}, {"message": "state cannot be changed. The head branch was deleted"}
            p["state"] = "OPEN"
            return 200, {}, {"number": n, "state": "open", "head": {"sha": p["headRefOid"]}}
        raise AssertionError(f"unexpected call {method} {path}")


class Base(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = Path(tmp.name)
        self.clock = Clock()
        self._saved = (rf.SLEEP, rf.NOW)
        rf.SLEEP, rf.NOW = self.clock.sleep, self.clock.now
        self.addCleanup(lambda: setattr(rf, "SLEEP", self._saved[0]) or setattr(rf, "NOW", self._saved[1]))
        self.state = self.dir / "state"

    def listing(self, numbers, extra=""):
        p = self.dir / "list.txt"
        p.write_text("# reopen list\n" + "".join(f"{n}\n" for n in numbers) + extra)
        return p

    def run_tool(self, prs, numbers, *args, fake=None, gap=2.0):
        fake = fake or FakeGitHub(prs, self.clock)
        gh = rf.GitHub(transport=fake, write_gap=gap)
        counts = rf.run(["--list", str(self.listing(numbers)), "--state", str(self.state), *args], gh=gh)
        return counts, fake

    def log(self, name="reopen-log.tsv"):
        p = self.state / name
        return [line.split("\t") for line in p.read_text().splitlines()] if p.exists() else []


class UnitTest(Base):
    def test_control(self):
        self.assertEqual(rf.parse_control("# c\napply 60\n"), ("apply", 60))
        self.assertEqual(rf.parse_control("apply 9999"), ("apply", rf.MAX_LIMIT))
        self.assertEqual(rf.parse_control("dry 5000"), ("dry", 5000))
        for text in ("", "off", "apply", "apply 0", "go 5", "apply -1"):
            self.assertEqual(rf.parse_control(text), ("off", 0), text)

    def test_list(self):
        p = self.listing([5, 3, 5], extra="7  # comment\n")
        self.assertEqual(rf.read_list(p), [5, 3, 7])
        bad = self.listing([1], extra="12a\n")
        with self.assertRaises(SystemExit):
            rf.read_list(bad)

    def test_decide(self):
        self.assertEqual(rf.decide(pr(1))[0], "reopen")
        self.assertEqual(rf.decide(pr(1, labels=("filed-early-reopened",)))[0], "reopen")   # a half-done run
        self.assertEqual(rf.decide(pr(1, branch=H2)), ("reopen", "head branch moved since the close"))
        self.assertEqual(rf.decide(pr(1, state="OPEN", labels=("filed-early-reopened",)))[0], "done")
        self.assertEqual(rf.decide(pr(1, state="OPEN", labels=()))[0], "label")
        for p, why in ((None, "not found"), (pr(1, merged=True, state="MERGED"), "merged"),
                       (pr(1, base="dev"), "not into main"), (pr(1, labels=("other",)), "not labelled filed-early"),
                       (pr(1, repo=None), "head repository deleted"), (pr(1, branch=None), "head branch deleted")):
            action, detail = rf.decide(p)
            self.assertEqual(action, "skip", p)
            self.assertIn(why, detail)
        self.assertEqual(rf.decide({"labels": None})[0], "retry")


class RunTest(Base):
    def prs(self, *numbers, **kw):
        return {n: pr(n, **kw) for n in numbers}

    def test_dry_run_writes_nothing(self):
        prs = self.prs(1, 2)
        prs[3] = pr(3, branch=None)
        counts, fake = self.run_tool(prs, [1, 2, 3], "--limit", "10")
        self.assertEqual(fake.writes(), [])
        self.assertEqual(counts["would reopen"], 2)
        self.assertEqual(counts["skip: head branch deleted"], 1)
        self.assertEqual([r[2] for r in self.log("dry-log.tsv")], ["would reopen", "would reopen",
                                                                   "skip: head branch deleted"])
        self.assertFalse((self.state / "reopen-log.tsv").exists())
        self.assertEqual(prs[1]["state"], "CLOSED")

    def test_apply_order_labels_comment_and_redo(self):
        prs = self.prs(10, 11)
        counts, fake = self.run_tool(prs, [10, 11], "--apply", "--limit", "10", "--comment")
        self.assertEqual(counts["reopened"], 2)
        self.assertEqual(fake.writes()[:4], [("POST", "repos/o/r/issues/10/labels"), ("PATCH", "repos/o/r/pulls/10"),
                                             ("DELETE", "repos/o/r/issues/10/labels/filed-early"),
                                             ("POST", "repos/o/r/issues/10/comments")])
        for n in (10, 11):
            self.assertEqual(prs[n]["state"], "OPEN")
            self.assertEqual([x["name"] for x in prs[n]["labels"]["nodes"]], ["filed-early-reopened"])
        body = [b for m, p, b in fake.calls if p.endswith("/comments")][0]["body"]
        self.assertIn(rf.MARKER, body)
        redo = (self.state / "merger-redo.tsv").read_text().splitlines()
        self.assertEqual([r.split("\t")[:2] for r in redo], [["10", H1], ["11", H1]])
        self.assertTrue(all(int(r.split("\t")[2]) <= self.clock.t + 2 * 86400 for r in redo))

    def test_idempotent_and_resumable(self):
        prs = self.prs(1, 2, 3)
        self.run_tool(prs, [1, 2, 3], "--apply", "--limit", "2")
        self.assertEqual([prs[n]["state"] for n in (1, 2, 3)], ["OPEN", "OPEN", "CLOSED"])
        counts, fake = self.run_tool(prs, [1, 2, 3], "--apply", "--limit", "2")
        self.assertEqual(counts["done before this run"], 2)
        self.assertEqual(counts["reopened"], 1)
        self.assertEqual({p for m, p in fake.writes()}, {"repos/o/r/issues/3/labels", "repos/o/r/pulls/3",
                                                         "repos/o/r/issues/3/labels/filed-early"})
        counts, fake = self.run_tool(prs, [1, 2, 3], "--apply", "--limit", "2")
        self.assertEqual(fake.calls, [])                      # nothing left: not even a read
        self.assertEqual(counts["left after this run"], 0)

    def test_open_ones(self):
        prs = {1: pr(1, state="OPEN", labels=("filed-early-reopened",)), 2: pr(2, state="OPEN", labels=())}
        counts, fake = self.run_tool(prs, [1, 2], "--apply")
        self.assertEqual(fake.writes(), [("POST", "repos/o/r/issues/2/labels")])   # a person reopened #2: labelled
        self.assertEqual(counts["already open"], 2)

    def test_gap_between_writes(self):
        prs = self.prs(1, 2)
        self.run_tool(prs, [1, 2], "--apply", gap=2.0)
        # each write waited until 2 s after the previous one: 6 writes, 5 gaps
        self.assertTrue(self.clock.slept)
        self.assertTrue(all(s <= 2.0 for s in self.clock.slept))
        self.assertGreaterEqual(sum(self.clock.slept), 2.0 * 5 - 1)

    def test_hourly_cap(self):
        self.state.mkdir()
        now = int(self.clock.t)
        (self.state / "reopen-log.tsv").write_text("".join(f"{now - 100}\t{9000 + i}\treopened\t\n" for i in range(5)))
        counts, fake = self.run_tool(self.prs(1), [1], "--apply", "--hourly", "5")
        self.assertIn("stopped: hourly cap reached", counts)
        self.assertEqual(fake.writes(), [])
        self.assertFalse(rf.failed(counts))

    def test_secondary_limit_waits_then_pauses_cleanly(self):
        prs = self.prs(1, 2)
        fake = FakeGitHub(prs, self.clock)
        fake.fail[("PATCH", "repos/o/r/pulls/1")] = [(403, {"retry-after": "30"}, {"message": "You have exceeded a secondary rate limit"})]
        counts, _ = self.run_tool(prs, [1, 2], "--apply", fake=fake)
        self.assertIn(30.0, self.clock.slept)
        self.assertEqual(counts["reopened"], 2)                 # the retry went through
        fake.fail[("PATCH", "repos/o/r/pulls/")] = [429, 429, 429]
        prs[3] = pr(3)
        counts, _ = self.run_tool(prs, [1, 2, 3], "--apply", fake=fake)
        self.assertTrue(any(k.startswith("paused: secondary rate limit") for k in counts), counts)
        self.assertFalse(rf.failed(counts))
        self.assertEqual(prs[3]["state"], "CLOSED")
        self.assertNotIn("3", [r[1] for r in self.log()])       # nothing logged: tried again next run
        counts, _ = self.run_tool(prs, [1, 2, 3], "--apply", fake=fake)
        self.assertEqual(prs[3]["state"], "OPEN")               # resumed: the label was already there

    def test_primary_limit_stops_at_once(self):
        prs = self.prs(1, 2)
        fake = FakeGitHub(prs, self.clock)
        fake.fail[("POST", "repos/o/r/issues/1/labels")] = [(403, {"x-ratelimit-remaining": "0"},
                                                            {"message": "API rate limit exceeded"})]
        counts, _ = self.run_tool(prs, [1, 2], "--apply", fake=fake)
        self.assertTrue(any(k.startswith("paused: primary rate limit") for k in counts), counts)
        self.assertEqual(len(fake.writes()), 1)

    def test_stop_after_the_reopen_still_logs_it(self):
        prs = self.prs(1)
        fake = FakeGitHub(prs, self.clock)
        fake.fail[("DELETE", "repos/o/r/issues/1/labels/")] = [(403, {"x-ratelimit-remaining": "0"}, {"message": "rate limit"})]
        counts, _ = self.run_tool(prs, [1], "--apply", fake=fake)
        self.assertEqual(self.log()[-1][2], "reopened")
        self.assertIn("after the reopen", self.log()[-1][3])
        self.assertTrue((self.state / "merger-redo.tsv").exists())

    def test_refused_reopen_is_final(self):
        prs = self.prs(1)
        fake = FakeGitHub(prs, self.clock)
        fake.fail[("PATCH", "repos/o/r/pulls/1")] = [(422, {}, {"message": "head branch was force-pushed"})]
        counts, _ = self.run_tool(prs, [1], "--apply", fake=fake)
        self.assertTrue(self.log()[-1][2].startswith("skip: GitHub refused the reopen"))
        counts, fake2 = self.run_tool(prs, [1], "--apply")
        self.assertEqual(fake2.calls, [])

    def test_token_refused_stops_and_fails(self):
        prs = self.prs(1)
        fake = FakeGitHub(prs, self.clock)
        fake.fail[("PATCH", "repos/o/r/pulls/1")] = [(403, {}, {"message": "Resource not accessible by integration"})]
        counts, _ = self.run_tool(prs, [1], "--apply", fake=fake)
        self.assertTrue(rf.failed(counts))

    def test_server_errors_retry_then_breaker(self):
        prs = self.prs(1, 2, 3, 4)
        fake = FakeGitHub(prs, self.clock)
        fake.fail[("PATCH", "repos/o/r/pulls/")] = [502] * 12
        counts, _ = self.run_tool(prs, [1, 2, 3, 4], "--apply", fake=fake)
        self.assertEqual(counts.get("retry"), 3)               # 3 tries each, then 3 pull requests in a row: stop
        self.assertTrue(any(k.startswith("stopped: 3 failures in a row") for k in counts), counts)
        self.assertTrue(rf.failed(counts))
        self.assertEqual([r[2][:6] for r in self.log()], ["retry:"] * 3)
        self.assertEqual(prs[4]["labels"]["nodes"], [{"name": "filed-early"}])   # never reached
        fake.fail.clear()
        counts, _ = self.run_tool(prs, [1, 2, 3, 4], "--apply", fake=fake)   # a retry is not final
        self.assertEqual(counts["reopened"], 4)

    def test_limit_and_label_created_once(self):
        prs = self.prs(1, 2, 3)
        fake = FakeGitHub(prs, self.clock, label_exists=False)
        counts, _ = self.run_tool(prs, [1, 2, 3], "--apply", "--limit", "1", fake=fake)
        self.assertEqual(counts["reopened"], 1)
        self.assertIn("stopped: limit reached", counts)
        self.assertEqual(sum(1 for m, p in fake.writes() if p == "repos/o/r/labels"), 1)

    def test_control_file_off(self):
        ctl = self.dir / "ctl"
        ctl.write_text("off\n")
        fake = FakeGitHub(self.prs(1), self.clock)
        counts = rf.run(["--list", str(self.listing([1])), "--state", str(self.state), "--control", str(ctl)],
                        gh=rf.GitHub(transport=fake))
        self.assertEqual(counts, {"off": 1})
        self.assertEqual(fake.calls, [])

    def test_dry_after_apply_reports_only_the_rest(self):
        prs = self.prs(1, 2)
        self.run_tool(prs, [1, 2], "--apply", "--limit", "1")
        counts, fake = self.run_tool(prs, [1, 2])
        self.assertEqual(counts["done before this run"], 1)
        self.assertEqual(counts["would reopen"], 1)


class WorkflowTest(unittest.TestCase):
    def test_guarantees(self):
        text = (ROOT / ".github/workflows/reopen-filed-early.yml").read_text()
        self.assertIn("cancel-in-progress: false", text)
        self.assertNotRegex(text, r"run cancel|/cancel|force-cancel")
        self.assertNotRegex(text, r"refs/heads/main\b(?!.*clone)")   # never pushes main
        self.assertIn("HEAD:refs/heads/reopen-state", text)
        self.assertIn("secrets.GITHUB_TOKEN", text)
        self.assertNotIn("OMA_APP", text)                            # not the merger's App budget
        self.assertIn('paths: [".github/reopen-list.txt", ".github/reopen-filed-early"]', text)
        self.assertIn("workflow_dispatch", text)

    def test_mode_step(self):
        """The workflow's Mode step: only the switch on main turns writes on; a manual start may only run dry or
        change the limit of an apply the switch already allows; the schedule never runs dry."""
        import subprocess
        text = (ROOT / ".github/workflows/reopen-filed-early.yml").read_text()
        script = re.search(r"id: mode\n(?:.*\n)*?\s+run: \|\n((?:          .*\n|\n)+)", text).group(1)
        script = "\n".join(line[10:] for line in script.splitlines())

        def mode(switch, event, input_mode="", input_limit=""):
            with tempfile.TemporaryDirectory() as d:
                os.makedirs(f"{d}/base/.github")
                Path(f"{d}/base/.github/reopen-filed-early").write_text("# comment\n" + switch + "\n")
                Path(f"{d}/base/.github/reopen-list.txt").write_text("1\n")
                Path(f"{d}/out").write_text("")
                env = {"PATH": os.environ["PATH"], "EVENT": event, "INPUT_MODE": input_mode,
                       "INPUT_LIMIT": input_limit, "GITHUB_OUTPUT": f"{d}/out"}
                subprocess.run(["bash", "-c", script], cwd=d, env=env, check=True, capture_output=True)
                return Path(f"{d}/control.txt").read_text().split()

        self.assertEqual(mode("dry 5000", "push"), ["dry", "5000"])
        self.assertEqual(mode("dry 5000", "schedule"), ["off", "5000"])
        self.assertEqual(mode("off", "schedule")[0], "off")
        self.assertEqual(mode("off", "workflow_dispatch", "apply", "60")[0], "off")      # the switch gates writes
        self.assertEqual(mode("dry 5000", "workflow_dispatch", "apply", "60")[0], "off")
        self.assertEqual(mode("off", "workflow_dispatch", "dry", "100"), ["dry", "100"])
        self.assertEqual(mode("apply 60", "schedule"), ["apply", "60"])
        self.assertEqual(mode("apply 60", "workflow_dispatch", "apply", "200"), ["apply", "200"])
        self.assertEqual(mode("apply 60", "workflow_dispatch", "switch", "200"), ["apply", "60"])

    def test_files_on_main(self):
        # the switch is the maintainers' to set (dry N to report, apply N to reopen; apply 60 since 12 Dec): it must read
        # as one of those with a limit, never fall back to off through a malformed line
        mode, limit = rf.parse_control((ROOT / ".github/reopen-filed-early").read_text())
        self.assertIn(mode, ("dry", "apply"))
        self.assertGreater(limit, 0)
        numbers = rf.read_list(ROOT / ".github/reopen-list.txt")
        self.assertTrue(numbers)
        self.assertEqual(len(numbers), len(set(numbers)))


if __name__ == "__main__":
    unittest.main()
