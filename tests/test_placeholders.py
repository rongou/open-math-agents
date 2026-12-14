#!/usr/bin/env python3
"""Regression test for scripts/placeholders.py. Run python3 -I tests/test_placeholders.py."""
import gzip
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
# The order of commands in ErdosProblems/614.lean previously made the generator
# read the body as "sorry open scoped Classical in", losing the answer entry.
SOURCE = """
namespace Demo

def first.answer : ℕ → ℕ := sorry

open scoped Classical in
/-- A value question. -/
@[category research open, question value]
theorem first : first.answer 0 = 0 := by sorry

def second.answer : ℕ := 3

open Nat in
theorem second : second.answer = 3 := rfl

def other.answer : ℕ := by sorry

open Nat
theorem third : True := trivial

end Demo
"""


def main():
    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp)
        (base / "scripts").mkdir()
        (base / "data").mkdir()
        script = base / "scripts/placeholders.py"
        shutil.copyfile(ROOT / "scripts/placeholders.py", script)
        with gzip.open(base / "data/fc_files.json.gz", "wt", encoding="utf-8") as f:
            json.dump({"Demo.lean": SOURCE}, f)
        problems = [
            {"id": f"Demo.{name}", "file": "Demo.lean", "lean": statement}
            for name, statement in [
                ("first", "theorem first : first.answer 0 = 0"),
                ("second", "theorem second : second.answer = 3"),
                ("third", "theorem third : True"),
            ]
        ]
        (base / "data/catalog.json").write_text(json.dumps({"problems": problems}), encoding="utf-8")
        subprocess.run([sys.executable, "-I", script], cwd=base, check=True)
        actual = json.loads((base / "data/placeholders.json").read_text(encoding="utf-8"))
        assert actual == {"Demo.first": ["Demo.first.answer"]}, actual


if __name__ == "__main__":
    main()
