"""Offline regression tests for the opt-in public evaluation."""
import json
import re
import runpy
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

root = Path(__file__).resolve().parents[1] / "public/research-data"
evaluate = runpy.run_path(str(root / "evaluate.py"))["evaluate"]
plan = dict(trial=1, plan="other", forecast=0.5, budget_minutes=20)
result = dict(trial=1, outcome="verified")


def score(*rows):
    return evaluate(map(json.dumps, rows))


class TestEvaluation(unittest.TestCase):
    def test_exact_example(self):
        blocks = re.findall(r"```jsonl\n(.*?)```", (root / "protocol.md").read_text(encoding="utf-8"), re.S)
        self.assertEqual(len(blocks), 2)
        with tempfile.TemporaryDirectory() as d:
            target = Path(d) / "cohort.jsonl"
            cmd = [sys.executable, "-I", str(root / "evaluate.py"), str(target)]
            target.write_text(blocks[0], encoding="utf-8")
            initial = json.loads(subprocess.check_output(cmd))
            self.assertEqual(initial["outcomes"]["missing"], 5)
            self.assertIsNone(initial["brier_score"])
            target.write_text("".join(blocks), encoding="utf-8")
            report = json.loads(subprocess.check_output(cmd + ["--plan-sha256", initial["plan_sha256"]]))
            self.assertEqual(report["planned"], 5)
            self.assertEqual(report["scored_trials"], 3)
            self.assertEqual(report["verified_fraction_bounds"], [0.2, 0.6])
            self.assertAlmostEqual(report["mean_forecast"], 1.4 / 3)
            self.assertAlmostEqual(report["brier_score"], 0.08)
            self.assertAlmostEqual(report["verified_fraction_scored"], 1 / 3)

    def test_duplicate_or_unknown_trial(self):
        for rows in ([plan, plan], [plan, result, result], [plan, dict(result, trial=2)],
                     [result], [plan, result, dict(plan, trial=2)], []):
            with self.assertRaises(ValueError):
                score(*rows)

    def test_strict_metadata(self):
        for change in (dict(trial=True), dict(user="name"), dict(budget_minutes=0), dict(forecast=True),
                       dict(plan="free text"), dict(forecast=2), dict(forecast=float("nan"))):
            with self.assertRaises(ValueError):
                score({**plan, **change})
        for change in (dict(outcome="pending"), dict(note="secret"), dict(trial=1.0)):
            with self.assertRaisesRegex(ValueError, "^Invalid record on line 2$"):
                score(plan, {**result, **change})
        with self.assertRaises(ValueError):
            evaluate([json.dumps(plan), '{"trial":1,"trial":1,"outcome":"verified"}'])
        with self.assertRaises(ValueError):
            score(plan, dict(plan, trial=2, budget_minutes=60))

    def test_digest(self):
        digest = score(plan)["plan_sha256"]
        self.assertEqual(evaluate([json.dumps(plan, sort_keys=True)], digest)["plan_sha256"], digest)
        with self.assertRaises(ValueError):
            evaluate([json.dumps(dict(plan, forecast=0.7))], digest)

    def test_unresolved(self):
        r = score(plan, dict(plan, trial=2), dict(result, outcome="missing"),
                  dict(result, trial=2, outcome="infrastructure"))
        self.assertEqual(r["verified_fraction_bounds"], [0, 1])
        self.assertEqual(r["outcomes"]["missing"], 1)
        self.assertEqual(r["outcomes"]["infrastructure"], 1)
        self.assertIsNone(r["mean_forecast"])
        self.assertIsNone(r["verified_fraction_scored"])


if __name__ == "__main__":
    unittest.main()
