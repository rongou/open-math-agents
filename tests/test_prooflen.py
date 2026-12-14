#!/usr/bin/env python3
"""tools/prooflen.py: comments and whitespace do not count; a replacement must be 5% and 20 characters shorter."""
import subprocess, sys, tempfile, unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import prooflen  # noqa: E402


class ProofLenTest(unittest.TestCase):
    def test_comments_and_whitespace_ignored(self):
        self.assertEqual(prooflen.strip("a b\n  c -- note\n/- x /- nested -/ y -/d"), "abcd")

    def test_comment_marker_inside_string_is_not_a_comment(self):
        self.assertEqual(prooflen.strip('s := "-- x /- y" ++ t'), 's:="--x/-y"++t')

    def test_lean_lexing_of_tokens_that_look_like_comments(self):
        # Lean reads these as code (12 Dec: each made a simpler scanner drop real code as a comment)
        self.assertEqual(prooflen.strip("have «/-» : True := trivial\nexact foo"), "have«/-»:True:=trivialexactfoo")
        self.assertEqual(prooflen.strip("def c := '«' -- »\nx"), "defc:='«'x")
        self.assertEqual(prooflen.strip("def c := '\"' -- \"\nx"), "defc:='\"'x")
        self.assertEqual(prooflen.strip('def a := r"\\" -- x\ny'), 'defa:=r"\\"y')
        self.assertEqual(prooflen.strip('def a := r#"""# -- x\ny'), 'defa:=r#"""#y')
        self.assertEqual(prooflen.strip("/--/ -/x"), "x")             # /-- is a doc comment: /--/ does not close it
        self.assertEqual(prooflen.strip("/-/-/x"), "x")               # /- skips one character: /-/-/ is closed
        self.assertEqual(prooflen.strip("/-! a /- b -/ c -/x"), "x")
        self.assertEqual(prooflen.strip("theorem h' : f '' s = x'' := h₁'"), "theoremh':f''s=x'':=h₁'")

    def test_padding_never_makes_a_proof_shorter(self):
        body = "theorem t : 1 + 1 = 2 := by\n" + "  norm_num [Nat.add_comm, Nat.mul_comm]\n" * 3
        for trick in ["def c := '«'\ndef s := \"» /-\"\n", "def c := '\"'\ndef s := \"/-\"\n",
                      "def a := r\"\\\"\ndef s := \"/-\"\n", "def a := r#\"\"\"#\ndef s := \"/-\"\n",
                      "def s := s!\"{\"/-\"}\"\n", "def c := '«' -- »  /-\n", "/--/ -/--\n", "def S := {x : Int //-1 < x}\n",
                      "def f := Id.run do let x <--1; pure x /-\n", "def a := ∑''«' /- »\n", "def a := 0x1F'«' -- » /-\n",
                      "def a := x.r\"\\\"/-\"\n", "def a := 1.e5'«' -- » /-\n", "have «/-» : True := trivial\n"]:
            padded = trick + body + "-- -/\n"
            self.assertIn("norm_num[Nat.add_comm,Nat.mul_comm]" * 3, prooflen.strip(padded), trick)
            self.assertGreaterEqual(len(prooflen.strip(padded)), len(prooflen.strip(body)), trick)

    def test_text_after_a_lean_error_counts(self):
        # Lean fails on these, reports it and parses on (running any #eval) from a point the scan cannot follow.
        line = "theorem t : 1 + 1 = 2 := by norm_num [Nat.add_comm, Nat.mul_comm]\n"
        body = "theorem t : 1 + 1 = 2 := by\n" + "  norm_num [Nat.add_comm, Nat.mul_comm]\n"
        for padded in ["def a := ('xy'--" + line, "def b := 1+'xy'--" + line, "def b := 1+'x'--" + line,
                       "def c := f ''\u00ab\n" + body + "def d := \u00bb\n", "def s := \"\\q\n" + body + "-- \"\n",
                       "def e := \u2211' x'--" + line]:
            self.assertIn("norm_num[Nat.add_comm,Nat.mul_comm]", prooflen.strip(padded), padded)

    def test_thresholds(self):
        self.assertTrue(prooflen.shorter(1000, 950))       # exactly 5% and 50 characters
        self.assertFalse(prooflen.shorter(1000, 951))      # under 5%
        self.assertFalse(prooflen.shorter(100, 81))        # 19% but only 19 characters
        self.assertTrue(prooflen.shorter(100, 80))

    def test_cli(self):
        with tempfile.TemporaryDirectory() as d:
            old, new, same = (Path(d) / n for n in ("old.lean", "new.lean", "same.lean"))
            old.write_text("by\n" + "  simp [h]\n" * 20)
            new.write_text("by simp [h]\n")
            same.write_text("-- golfed\nby\n" + "simp [h]\n" * 20)
            run = lambda a, b: subprocess.run([sys.executable, "-I", str(ROOT / "tools/prooflen.py"), str(a), str(b)],
                                              capture_output=True, text=True, check=True).stdout.split()
            self.assertEqual(run(old, new), ["shorter", "9", "142"])
            self.assertEqual(run(old, same)[0], "not_shorter")


if __name__ == "__main__":
    unittest.main()
