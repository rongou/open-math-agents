#!/usr/bin/env python3
"""The Lean lexer shared by tools/lint.py and tools/prooflen.py (lean_scan): both copies are the same, and it reads
Lean text the way Lean 4 does. Run: python3 -I tests/test_leanlex.py"""
import sys, unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import prooflen  # noqa: E402

BEGIN, END = "# ---- Lean 4 lexer (begin", "# ---- Lean 4 lexer (end) ----"


def block(path):
    text = (ROOT / "tools" / path).read_text(encoding="utf-8")
    return text[text.index(BEGIN):text.index(END)]


def code(s):
    spans, _ = prooflen.lean_scan(s)
    return "".join(s[a:b] for a, b in spans)


def kinds(s):
    return [k for k, _, _ in prooflen.lean_scan(s)[1]]


class LeanLexTest(unittest.TestCase):
    def test_same_copy_in_both_tools(self):
        self.assertEqual(block("lint.py"), block("prooflen.py"))

    def test_comments(self):
        self.assertEqual(code("a -- x\nb /- c /- d -/ e -/ f"), "a \nb  f")
        self.assertEqual(code("/-- doc /- in -/ -/x /-! mod -/y"), "x y")
        self.assertEqual(code("/--/ -/x"), "x")          # /-- then body "/ ": closes at -/
        self.assertEqual(code("/-/-/x"), "x")            # /- skips one character, so "/" is not an opener
        self.assertEqual(code("/-x-/y"), "y")
        self.assertEqual(kinds("/- open"), ["open"])

    def test_identifiers_and_quotes(self):
        self.assertEqual(code("h' x'' f '' s h₁' «a /- b» c"), "h' x'' f '' s h₁' «a /- b» c")
        self.assertEqual(kinds("h' x'' f '' s ⁻¹' t ∑' i"), [])
        self.assertEqual(code("x'«'--»\ny"), "x'«'--»\ny")   # x' is a name, then «'--» is one
        self.assertEqual(code("c := '«' -- »\ny"), "c := '«' \ny")
        for lit in ["'a'", "'\\''", "'\\\\'", "'\\x41'", "'\\u0041'", "'\"'", "'«'", "'-'", "' '"]:
            self.assertEqual(kinds("c := " + lit), ["char"], lit)
            self.assertEqual(code("c := " + lit + " -- z"), "c := " + lit + " ", lit)
        self.assertEqual(kinds("c := ('a', ['b'], ⟨'c'⟩, {'d'})"), ["char"] * 4)
        self.assertEqual(kinds("c := +'a'")[:1], ["char?"])  # after another symbol: Lean's token table decides
        self.assertEqual(code("xs[i]'h' -- c"), "xs[i]'h' ")    # ]' is a token: h' is a name, no 'h' literal
        self.assertEqual(kinds("xs[i]'h'"), [])
        self.assertEqual(kinds("c := 0x1F'«'")[:1], ["char?"])
        self.assertEqual(kinds("c := 1.e5'«'")[:1], ["char?"])
        self.assertEqual(kinds("c := ∑''«'")[:1], ["char?"])

    def test_strings(self):
        self.assertEqual(code('s := "a -- /-" -- c'), 's := "a -- /-" ')
        self.assertEqual(code('s := "\\" -- " -- c'), 's := "\\" -- " ')
        self.assertEqual(code('s := r"\\" -- c'), 's := r"\\" ')
        self.assertEqual(code('s := r#"""# -- c'), 's := r#"""# ')
        self.assertEqual(code('s := r##"a"# "##x'), 's := r##"a"# "##x')
        self.assertEqual(code('s := bar"x"'), 's := bar"x"')   # an identifier ending in r: no raw string
        self.assertEqual(code('s := x.r"\\"" -- c'), 's := x.r"\\"" ')   # x.r is a name: a plain string
        self.assertEqual(kinds('s := s!"{x} {y + 1}"'), [])
        self.assertEqual(kinds('s := s!"{"/-"}"')[:1], ["interp?"])
        self.assertEqual(kinds('s := s!"{x /- c -/}"')[:1], ["interp?"])
        self.assertEqual(kinds('s := ("a")r"b"')[:1], ["raw?"])
        self.assertEqual(kinds('s := "open'), ["open"])

    def test_comment_markers_after_symbols(self):
        self.assertEqual(kinds("{x : Int //-1 < x}")[:1], ["comment?"])
        self.assertEqual(kinds("let x <--1"), ["comment?"])
        self.assertEqual(kinds("simp-- note\nexact h'-- note\n2-- n\n(a)-- n\n[h]--\n(--\n,--"), [])
        self.assertEqual(kinds("a +-- n"), ["comment?"])
        self.assertEqual(kinds("x -/-- y")[:1], ["comment?"])

    def test_lean_errors(self):
        # Lean fails on these and parses on from where it failed, which the scan must not read as a comment
        self.assertEqual(kinds("('xy'--x"), ["badchar"])          # Lean goes on at --x
        self.assertEqual(kinds("('\\q'--x"), ["badchar"])
        self.assertEqual(kinds("1+'xy'--x"), ["char?"])           # or ' ends a token: cannot know
        self.assertEqual(kinds("\u2211' x'--x"), ["char?"])
        self.assertEqual(kinds("\u2211' x''--x"), ["char?"])
        self.assertEqual(kinds("f ''\u00ab\nx\n\u00bb"), ["char?"])  # '' is no token without Mathlib
        self.assertEqual(kinds('s := "\\q"'), ["badesc"])
        self.assertEqual(kinds('s := "\\x4g"'), ["badesc"])
        self.assertEqual(kinds('s := "a\\\n\nb"'), ["badesc"])    # a string gap holds one newline
        self.assertEqual(kinds('s := "a\\\n   b\\x41\\u0041\\t"'), [])
        self.assertEqual(kinds('s := "\\{"'), ["interp?"])       # only s!"..." takes \{

    def test_quotes_after_symbols_as_on_main(self):
        # Either reading of the quote (end of a token, or a failed character literal) gives the same text after it
        for s in ["Subtype.val '' B0 \u2227 x", "\u03c1 \u207b\u00b9' Q2 = Q1", "g2.symm \u207b\u00b9' s2\n",
                  "(Phi '' K'):=", "(zp '' V\u2081) \u2229 (zp '' V\u2082)", "\u2211' c':\u2115,wP c'* U",
                  "(fun s => -s) \u207b\u00b9' (-S) = S", "\u2200' \u2200' \u2200' ((r", "\u03a3' g'' : J",
                  "J \u207b\u00b9' D'' \u2229 (P", "(f \u207b\u00b9' A') - (c", "x\u2208h4 '' P'\u2194-x\u2208h4 '' P':=(by"]:
            self.assertEqual(kinds(s), [], s)

    def test_quotes_in_merged_and_open_proofs(self):
        # 12 Dec: honest files refused. tag='D' then: a letter in quotes after a symbol, whitespace after it, is the
        # literal 'D' or (if =' were a token) the name D', ending at the same place; \ skipped by a failed literal
        # starts nothing (⁻¹' V' \ is the token \ either way).
        for s in ["if tag='D' then do\n", "else if tag='S' ∨ tag='O' ∨ tag='C' then", "by_cases ht : tag='T'\n", "(c='x', d='y')",
                  "f ⁻¹' V' \\\n  (h"]:
            self.assertEqual([k for k in kinds(s) if k != "char"], [], s)
            self.assertEqual(code(s), s, s)
        # still undecided: not a letter, no whitespace after it, a numeral before it, or something special skipped
        for s in ["c := ='«' x", "c := ='a'--x", "c := ='a'", "c := ='1' x", "c := 0x1F'a' x", "c := ='\\'' x",
                  "∑' x' «\n", "∑' x' --\n", "∑' x' '\n"]:
            self.assertIn("char?", kinds(s), s)

    def test_long_quote_runs_stay_fast(self):
        import time
        t = time.time()
        prooflen.lean_scan("\u2211' x" + "'" * 200000 + "--x")
        prooflen.lean_scan("\u2211' " * 100000)
        self.assertLess(time.time() - t, 5)


if __name__ == "__main__":
    unittest.main()
