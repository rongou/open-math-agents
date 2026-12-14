"""verdict_one.sh reads the one-file rule from refs/pull/<n>/head before refs/pull/<n>/merge (.github/batch-head-routes).

Reading a merge ref, or GET pulls/<n> mergeable, makes GitHub build and write a test merge. While the switch is on
main, the merger proves the changed file from the head (tools/batch_heads.py files) and reads the merge ref only when
the head cannot prove it. Each case runs the real verdict_one.sh twice, with the head route and with the merge ref, and
the decision, the reason and every GitHub call must be the same. The merge API (only a fallback after a failed merge by
git) is tried at most twice."""
import fcntl
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

REPO = Path(__file__).resolve().parents[1]
GH = """#!/bin/sh
printf '%s\\n' "$*" >> "$GH_LOG"
case "$*" in
  "api repos/example/test/pulls/7") cat "$PR_JSON" ;;
  "api repos/example/test/pulls/7/files") echo '[{"filename":"proofs/New.lean","status":"added"}]' ;;
  "api repos/example/test/contents/proofs/New.lean?ref=$HEAD_SHA --jq .content")
    echo dGhlb3JlbSB0IDogVHJ1ZSA6PSB0cml2aWFsCg==
    exit "$CONTENTS_RC" ;;
  "api -X PUT repos/example/test/pulls/7/merge"*)
    [ -e "$MERGE_REFUSED" ] || { echo '{"sha": "0000000000000000000000000000000000000001"}'; exit 0; }
    echo 'gh: Base branch was modified. Review and try the merge again. (HTTP 405)'; exit 1 ;;
  *"/comments -f body="*) ;;
  *) exit 1 ;;
esac
"""
LONG = "theorem t : True := by\n" + "".join(f"  have h{i} : True := trivial\n" for i in range(12)) + "  trivial\n"
SHORT = "theorem t : True := trivial\n"


class HeadRouteTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.source, self.bin = self.root / "origin", self.root / "bin"
        for d in (self.source, self.bin):
            d.mkdir(parents=True)
        self.git("init", "-q", "-b", "main")
        for key, value in (("user.email", "t@example.com"), ("user.name", "t"), ("uploadpack.allowFilter", "true"),
                           ("uploadpack.allowAnySHA1InWant", "true")):
            self.git("config", key, value)
        self.write("README", "main\n")
        self.write("proofs/Old.lean", LONG)
        self.write("statements/S.lean", "theorem s : True := trivial\n")
        self.commit("main")
        self.write("statements/T.lean", "theorem t : True := trivial\n")
        self.commit("main moves")
        (self.bin / "gh").write_text(GH)
        (self.bin / "gh").chmod(0o755)
        (self.bin / "sleep").write_text("#!/bin/sh\nexit 0\n")   # the merge API's pause between attempts
        (self.bin / "sleep").chmod(0o755)

    def git(self, *args):
        return subprocess.check_output(["git", "-C", str(self.source), *args], text=True).strip()

    def write(self, path, text):
        (self.source / path).parent.mkdir(parents=True, exist_ok=True)
        (self.source / path).write_text(text)

    def commit(self, message):
        self.git("add", "-A")
        self.git("commit", "-qm", message)
        return self.git("rev-parse", "HEAD")

    def pull(self, files, parent="main~1", merge_ref=True):
        """refs/pull/7/head: one commit on parent writing files ({path: text}); and GitHub's test merge into main"""
        self.git("checkout", "-q", "--detach", parent)
        for path, text in files.items():
            self.write(path, text)
        head = self.commit("submission")
        self.git("checkout", "-q", "main")
        self.git("update-ref", "refs/pull/7/head", head)
        if merge_ref:
            tree = self.git("merge-tree", "--write-tree", "main", head)
            self.git("update-ref", "refs/pull/7/merge", self.git("commit-tree", tree, "-p", "main", "-p", head, "-m", "m"))
        else:
            subprocess.run(["git", "-C", str(self.source), "update-ref", "-d", "refs/pull/7/merge"], check=True)
        return head

    def verdict(self, head, verdict, routes, refused=False, keep_graph=False, advertise_at_lint=None, shared=None,
                busy=False, fail_diff=False, fail_contents=False):
        ws = self.root / ("ws-on" if routes else "ws-off")
        kept = ("head-graph.git", "head-graph.git.lock") if keep_graph else ()
        for name in kept:   # the shared graph and its lock (same inode, so a lock held on it stays held)
            os.replace(ws / name, self.root / name)
        shutil.rmtree(ws, ignore_errors=True)
        ws.mkdir()
        for name in kept:
            os.replace(self.root / name, ws / name)
        slot = ws / "work_1"
        (slot / "artifact").mkdir(parents=True)
        subprocess.run(["git", "clone", "-q", "--depth", "1", self.source.as_uri(), "base"], cwd=slot, check=True)
        base = slot / "base"
        (base / "data").mkdir(exist_ok=True)
        (base / "data/catalog.json").write_text('{"problems": []}')
        (base / "tools").mkdir()
        shutil.copy(REPO / "tools/batch_heads.py", base / "tools")
        if fail_diff:
            (base / "tools/batch_heads.py").write_text("raise SystemExit(1)\n")
        shutil.copy(REPO / "tools/prooflen.py", base / "tools")
        if advertise_at_lint is not None:
            # Move the test remote only when the worker asks for the lint base.
            (base / "tools/verify_writer_head.py").write_text(
                "import subprocess\n"
                f"repo = {str(self.source)!r}\n"
                f"subprocess.run(['git', '-C', repo, 'update-ref', 'refs/heads/main', {advertise_at_lint!r}], check=True)\n"
                "main = subprocess.check_output(['git', '-C', repo, 'rev-parse', 'main'], text=True).strip()\n"
                "print(main + '\\trefs/heads/main')\n")
        (base / "tools/lint.py").write_text(
            'import json\nprint(json.dumps({"ok": True, "errors": [], "polarity": "proof", "type": "proof", "kind": "closed"}))\n')
        (ws / "base/.github").mkdir(parents=True)
        if shared:
            subprocess.run(["git", "init", "-q", ws / "base"], check=True)
            subprocess.run(["git", "-C", ws / "base", "fetch", "-q", "--depth=1",
                            self.source.as_uri(), shared], check=True)
            subprocess.run(["git", "-C", ws / "base", "update-ref", "HEAD", shared], check=True)
            lock = (ws / "base.lock").open("a")
            self.addCleanup(lock.close)
            if busy:
                fcntl.flock(lock, fcntl.LOCK_EX)
        if routes:
            shutil.copy(REPO / ".github/batch-head-routes", ws / "base/.github")
        (slot / "artifact/pr.txt").write_text("7\n")
        (slot / "artifact/verdict.json").write_text(json.dumps({"verdict": verdict, "reason": "the reason"}))
        pr = {"number": 7, "state": "open", "base": {"ref": "main"}, "head": {"sha": head}, "changed_files": 1,
              "created_at": "2026-11-29T07:00:00Z", "draft": False, "labels": [], "title": "p"}
        (ws / "pr.json").write_text(json.dumps(pr))
        log = ws / "gh.log"
        log.write_text("")
        refused_flag = ws / "refused"
        if refused:
            refused_flag.touch()
        env = {**os.environ, "REPO": "example/test", "HEAD_SHA": head, "RUN_URL": "https://example.invalid/run",
               "RUN_ID": "1", "RUN_ATTEMPT": "1", "GH_LOG": str(log), "PR_JSON": str(ws / "pr.json"),
               "MERGE_REFUSED": str(refused_flag), "GITHUB_WORKSPACE": str(ws), "OMA_COMMENT_EVERY": "0",
               "OMA_FILED_EARLY_RULE_AT": "2100-01-01T00:00:00Z", "GH_GET_PAUSE": "0",
               "CONTENTS_RC": "1" if fail_contents else "0",
               "PATH": str(self.bin) + os.pathsep + os.environ["PATH"]}
        for name in ("OMA_PREREQ_CACHE", "OMA_ORDER_TICKET", "OMA_ORDER_MODE", "RUNNER_TEMP", "REMERGE"):
            env.pop(name, None)
        result = subprocess.run(["bash", REPO / "tools/verdict_one.sh"], cwd=slot, env=env, text=True,
                                capture_output=True)
        self.assertEqual(result.returncode, int(fail_contents), result.stdout + result.stderr)
        read = lambda name: (slot / name).read_text() if (slot / name).exists() else ""
        return {"decision": read("decision.txt"), "reason": read("reason.txt"), "calls": log.read_text(),
                "headref": "headref=" in result.stdout, "remerge": (slot / "remerge.flag").exists(),
                "lint_local": "lintlocal=" in result.stdout, "lint_remote": "lintremote=" in result.stdout,
                "lint_reused": "lintreuse=" in result.stdout, "statement": read("base/statements/S.lean")}

    def same_both_ways(self, head, verdict, head_route=True, refused=False):
        on, off = self.verdict(head, verdict, True, refused), self.verdict(head, verdict, False, refused)
        self.assertEqual(on["headref"], head_route)
        self.assertFalse(off["headref"])
        for key in ("decision", "reason", "calls", "remerge"):
            self.assertEqual(on[key], off[key], key)
        return on

    def test_accepted_new_proof(self):
        out = self.same_both_ways(self.pull({"proofs/New.lean": SHORT}), "accepted")
        self.assertTrue(out["decision"].startswith("accepted\nproofs/New.lean\n"))
        self.assertEqual(out["calls"].count("-X PUT repos/example/test/pulls/7/merge"), 1)

    def test_graph_holding_main_needs_no_lock(self):
        # Every review reads the shared graph while the switch is on: one that already holds this main must not queue
        # behind a slot that is fetching (head-graph.lock held here for the whole second run).
        head = self.pull({"proofs/New.lean": SHORT})
        self.assertTrue(self.verdict(head, "accepted", True)["headref"])
        ws = self.root / "ws-on"
        with open(ws / "head-graph.git.lock", "a") as held:
            fcntl.flock(held, fcntl.LOCK_EX)
            out = self.verdict(head, "accepted", True, keep_graph=True)
        self.assertTrue(out["headref"])
        self.assertTrue(out["decision"].startswith("accepted\nproofs/New.lean\n"))

    def test_lint_reuses_only_the_still_advertised_main(self):
        self.write("data/catalog.json", '{"problems": []}')
        self.write("reductions/R.lean", "import Mathlib\n")
        main = self.commit("lint inputs")
        head = self.pull({"proofs/New.lean": SHORT}, parent=main)
        same = self.verdict(head, "accepted", True, advertise_at_lint=main)
        self.assertTrue(same["headref"] and same["lint_reused"])
        self.write("statements/S.lean", "-- newer prerequisite\n")
        newer = self.commit("update prerequisite")
        self.git("reset", "--hard", main)
        moved = self.verdict(head, "accepted", True, advertise_at_lint=newer)
        self.assertTrue(moved["headref"])
        self.assertFalse(moved["lint_reused"])
        self.assertEqual(moved["statement"], "-- newer prerequisite\n")

    def test_files_api_can_reuse_exact_live_checkout(self):
        main = self.git("rev-parse", "main")
        head = self.pull({"proofs/New.lean": SHORT}, merge_ref=False)
        out = self.verdict(head, "accepted", False, advertise_at_lint=main)
        self.assertIn("pulls/7/files", out["calls"])
        self.assertIn("contents/proofs/New.lean?ref=" + head, out["calls"])
        self.assertTrue(out["lint_reused"])
        self.assertTrue(out["decision"].startswith("accepted\nproofs/New.lean\n"))

    def test_files_api_reuses_checked_blob_when_diff_falls_back(self):
        body = "-- exact pull head\n" + SHORT
        head = self.pull({"proofs/New.lean": body}, merge_ref=False)
        out = self.verdict(head, "accepted", True, fail_diff=True)
        self.assertIn("pulls/7/files", out["calls"])
        self.assertNotIn("/contents/", out["calls"])
        self.assertEqual((self.root / "ws-on/work_1/base/proofs/New.lean").read_text(), body)
        self.assertTrue(out["decision"].startswith("accepted\nproofs/New.lean\n"))

    def test_failed_contents_stops_before_lint_refresh_and_writes(self):
        main = self.git("rev-parse", "main")
        head = self.pull({"proofs/New.lean": SHORT}, merge_ref=False)
        out = self.verdict(head, "accepted", False, advertise_at_lint="main~1", fail_contents=True)
        self.assertIn("contents/proofs/New.lean?ref=" + head, out["calls"])
        self.assertNotRegex(out["calls"], r"-X |/comments|/merge")
        self.assertEqual(self.git("rev-parse", "main"), main)
        self.assertFalse(out["lint_remote"] or out["lint_reused"])
        self.assertFalse((self.root / "ws-off/work_1/base/proofs/New.lean").exists())

    def test_live_main_can_come_from_dispatcher_only_on_exact_match(self):
        self.write("data/catalog.json", '{"problems": []}')
        self.write("reductions/R.lean", "import Mathlib\n")
        main = self.commit("lint inputs")
        head = self.pull({"proofs/New.lean": SHORT}, parent=main)
        self.write("statements/S.lean", "-- fresh statement\n")
        new = self.commit("new prerequisite")
        for shared, busy, expected in ((main, False, False), (new, True, False), (new, False, True)):
            self.git("reset", "--hard", main)
            result = self.verdict(head, "accepted", True, advertise_at_lint=new, shared=shared, busy=busy)
            self.assertEqual(result["lint_local"], expected)
            self.assertEqual(result["lint_remote"], not expected)
            self.assertEqual(result["statement"], "-- fresh statement\n")
            self.assertTrue(result["decision"].startswith("accepted\nproofs/New.lean\n"))
            slot = self.root / "ws-on/work_1/base"
            shutil.rmtree(self.root / "ws-on/base")
            self.assertFalse((slot / ".git/objects/info/alternates").exists())
            subprocess.run(["git", "--no-lazy-fetch", "-C", slot, "cat-file", "-e",
                            new + ":statements/S.lean"], check=True)

    def test_no_merge_ref_needed(self):
        out = self.verdict(self.pull({"proofs/New.lean": SHORT}, merge_ref=False), "accepted", True)
        self.assertTrue(out["headref"])
        self.assertTrue(out["decision"].startswith("accepted\nproofs/New.lean\n"))
        self.assertNotIn("pulls/7/files", out["calls"])

    def test_shorter_replacement(self):
        out = self.same_both_ways(self.pull({"proofs/Old.lean": SHORT}), "accepted")
        self.assertTrue(out["decision"].startswith("accepted\nproofs/Old.lean\n"))
        self.assertTrue(out["decision"].rstrip().endswith("replace"))
        self.assertIn("ACCEPTED: shorter proof", out["calls"])

    def test_replacement_not_shorter(self):
        out = self.same_both_ways(self.pull({"proofs/Old.lean": LONG.replace("trivial\n", "trivial \n", 1)}), "accepted")
        self.assertIn("already proved: `proofs/Old.lean` is on main", out["reason"])
        self.assertNotIn("/merge", out["calls"])

    def test_rejected_new_proof(self):
        out = self.same_both_ways(self.pull({"proofs/New.lean": SHORT}), "rejected")
        self.assertEqual(out["reason"], "the reason\n")

    def test_two_files_wait_for_the_merge_ref(self):
        out = self.same_both_ways(self.pull({"proofs/A.lean": SHORT, "proofs/B.lean": SHORT}), "accepted",
                                  head_route=False)
        self.assertIn("must add exactly one file", out["reason"])

    def test_changed_statement_waits_for_the_merge_ref(self):
        out = self.same_both_ways(self.pull({"statements/S.lean": "theorem s : 1 = 1 := rfl\n"}), "accepted",
                                  head_route=False)
        self.assertIn("must add exactly one file", out["reason"])

    def test_replacement_changed_on_main_waits_for_the_merge_ref(self):
        head = self.pull({"proofs/Old.lean": SHORT}, merge_ref=False)
        self.write("proofs/Old.lean", LONG + "-- touched on main\n")
        main = self.commit("main touches the proof")
        # the merge ref as GitHub would write it had it resolved the conflict for the head
        index = {**os.environ, "GIT_INDEX_FILE": str(self.root / "index")}
        run = lambda *a: subprocess.check_output(["git", "-C", str(self.source), *a], text=True, env=index).strip()
        run("read-tree", main)
        run("update-index", "--cacheinfo", "100644," + run("rev-parse", head + ":proofs/Old.lean") + ",proofs/Old.lean")
        merge = run("commit-tree", run("write-tree"), "-p", main, "-p", head, "-m", "m")
        self.git("update-ref", "refs/pull/7/merge", merge)
        out = self.same_both_ways(head, "accepted", head_route=False)
        self.assertTrue(out["decision"].rstrip().endswith("replace"))

    def test_merge_api_tried_twice(self):
        out = self.same_both_ways(self.pull({"proofs/New.lean": SHORT}), "accepted", refused=True)
        self.assertEqual(out["calls"].count("-X PUT repos/example/test/pulls/7/merge"), 2)
        self.assertTrue(out["remerge"])
        self.assertIn("the merge is retried automatically in a few minutes", out["calls"])


if __name__ == "__main__":
    unittest.main()
