"""tools/pending_items.py and pending_states.passed_checks: the desk's list of taken problems (12 Dec 2026).

python3 -I tests/test_pending_items.py
"""
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

TOOLS = Path(__file__).resolve().parent.parent / "tools"
sys.path.insert(0, str(TOOLS))
import pending_items  # noqa: E402
import pending_states  # noqa: E402

CUT = "2026-12-11T00:00:00Z"
NEW, OLD = "2026-12-12T08:00:00Z", "2026-12-01T08:00:00Z"


def pr(n, title, at=NEW, by="alice"):
    return {"number": n, "title": title, "created_at": at, "by": by, "head": "%040x" % n}


class Items(unittest.TestCase):
    def test_rules(self):
        rows = [
            pr(1, "erdos-1"),
            pr(2, "proof: erdos-2", by="bob"),
            pr(3, "erdos-3", at=OLD),                       # older than the cut, not passed: out (as before)
            pr(4, "erdos-4", at=OLD),                       # older but passed: in, ok
            pr(5, "erdos-5"),                               # rejected: out
            pr(6, "Physics result: heat-flow-x", by="carol"),
            pr(7, "[batch] 3 files", by="dave"),
            pr(8, "[batch] old", at=OLD, by="erin"),        # an old batch, not passed: out
            pr(10, "[batch] old passed", at=OLD, by="erin"),  # an old batch, passed: out (a batch passes as a whole)
            pr(11, "[batch] new passed", by="erin"),          # a new batch, passed: in, without ok
            pr(9, "Add a page about things"),               # not a problem id
        ]
        batches = {"7": ["proofs/p-a.lean", "statements/p-b.lean"], "8": ["proofs/p-c.lean"], "99": ["proofs/p-z.lean"],
                   "10": ["proofs/p-d.lean"], "11": ["proofs/p-e.lean"]}
        out = pending_items.items(rows, CUT, {"5": True}, {"4": True, "10": True, "11": True}, batches)
        self.assertEqual(out, [
            {"id": "erdos-1", "pr": 1, "since": NEW, "by": "alice"},
            {"id": "erdos-2", "pr": 2, "since": NEW, "by": "bob"},
            {"id": "erdos-4", "pr": 4, "since": OLD, "by": "alice", "ok": True},
            {"id": "heat-flow-x", "pr": 6, "since": NEW, "by": "carol"},
            {"id": "p-a", "pr": 7, "since": NEW, "by": "dave", "f": "proofs/p-a.lean"},
            {"id": "p-b", "pr": 7, "since": NEW, "by": "dave", "f": "statements/p-b.lean"},
            {"id": "p-e", "pr": 11, "since": NEW, "by": "erin", "f": "proofs/p-e.lean"},
        ])

    def test_batch_files_and_cli(self):
        with tempfile.TemporaryDirectory() as d:
            d = Path(d)
            (d / "ob").write_text("7 dave 1795950000\n12 erin 1795950100\n")
            (d / "ob.paths").write_text("7\tproofs/p-a.lean\n7\tnot/a/path.txt\n12\tproofs/p-q.lean\n13\tproofs/unlisted.lean\n")
            self.assertEqual(pending_items.batch_files(str(d / "ob")), {"7": ["proofs/p-a.lean"], "12": ["proofs/p-q.lean"]})
            self.assertEqual(pending_items.batch_files(str(d / "missing")), {})
            self.assertEqual(pending_items.batch_files(""), {})
            # a description listing more files than a batch may hold is not trusted; an undecodable list is none
            (d / "big").write_text("5 mallory 1795950000\n")
            (d / "big.paths").write_text("".join("5\tproofs/x-%d.lean\n" % i for i in range(201)))
            self.assertEqual(pending_items.batch_files(str(d / "big")), {})
            (d / "big.paths").write_bytes(b"5\tproofs/\xff.lean\n")
            self.assertEqual(pending_items.batch_files(str(d / "big")), {})
            (d / "open_all.jsonl").write_text("\n".join(json.dumps(r) for r in [pr(7, "[batch] x", by="dave"), pr(1, "erdos-1")]) + "\n")
            (d / "st_rejected.json").write_text("{}")
            (d / "st_passed.json").write_text('{"1": true}')
            res = subprocess.run([sys.executable, "-I", str(TOOLS / "pending_items.py"), "open_all.jsonl", CUT, "ob"],
                                 cwd=d, capture_output=True, text=True, check=True)
            self.assertEqual(json.loads(res.stdout), [
                {"id": "p-a", "pr": 7, "since": NEW, "by": "dave", "f": "proofs/p-a.lean"},
                {"id": "erdos-1", "pr": 1, "since": NEW, "by": "alice", "ok": True},
            ])
            # without the batch list (unreadable, or an older loop): published as before, without the batches
            res = subprocess.run([sys.executable, "-I", str(TOOLS / "pending_items.py"), "open_all.jsonl", CUT],
                                 cwd=d, capture_output=True, text=True, check=True)
            self.assertEqual([r["id"] for r in json.loads(res.stdout)], ["erdos-1"])

    def test_batch_author_cap(self):
        # one author's open batches take at most BATCH_AUTHOR_MAX distinct files off the desk, all batches together
        cap = pending_items.BATCH_AUTHOR_MAX
        self.assertEqual(cap, 200)
        rows = [pr(20 + k, "[batch] %d" % k, by="Mallory" if k % 2 == 0 else "mallory") for k in range(4)]
        rows.append(pr(30, "[batch] honest", by="dave"))
        batches = {str(20 + k): ["proofs/m-%d.lean" % (k * 150 + i) for i in range(150)] for k in range(4)}
        batches["21"][:5] = batches["20"][:5]   # the same file in two batches counts once
        batches["30"] = ["proofs/d-1.lean"]
        out = pending_items.items(rows, CUT, {}, {}, batches)
        m = [r for r in out if r["by"].lower() == "mallory"]
        self.assertEqual(len({r["f"] for r in m}), cap)
        self.assertEqual({r["pr"] for r in m}, {20, 21})          # the listing's first batches, then nothing
        self.assertTrue(any(r["pr"] == 21 and r["f"] == batches["20"][0] for r in m))
        self.assertEqual([r["id"] for r in out if r["by"] == "dave"], ["d-1"])   # other authors unaffected


class Passed(unittest.TestCase):
    def test_passed_checks(self):
        h = {str(n): "%040x" % n for n in (1, 2, 3, 4, 5)}
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "done").mkdir()
            rows = [
                ["1", h["1"], "1", "u", "t", "success", "check-proof #1"],      # passed, current head
                ["2", "%040x" % 99, "1", "u", "t", "success", "check-proof #2"],  # passed an older head: no
                ["3", h["3"], "1", "u", "t", "failure", "batch #3"],             # failed: no
                ["5", h["5"], "1", "u", "t", "success", "batch #5"],             # passed but rejected: no
            ]
            (root / "queue.tsv").write_text("".join("\t".join(r) + "\n" for r in rows))
            (root / "done" / ("pr.4." + h["4"])).write_text("")                 # verdict receipt, current head
            (root / "done" / ("pr.2." + "%040x" % 98)).write_text("")           # receipt for an older head: no
            self.assertEqual(pending_states.passed_checks(root, h, {"5"}), {"1", "4"})
            # every "verdict" row still counts for st_verdict.json as before (any conclusion)
            self.assertEqual(pending_states.matching_checks(root / "queue.tsv", h), {"1", "3", "5"})
            os.remove(root / "queue.tsv")
            (root / "queue.tsv").write_text("")
            self.assertEqual(pending_states.passed_checks(root, h, set()), {"4"})


if __name__ == "__main__":
    unittest.main()
