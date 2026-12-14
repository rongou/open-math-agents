import Mathlib

/-!
# A228803: Denominators of rational numbers having continued fraction consisting entirely of 1s and 2s.

Source: https://oeis.org/A228803
Credit: @jeonbik

Conventions (following the source entry, its example and its Mathematica program,
and mirroring the merged statement for the complement A228804):
* A rational number `q` has a continued fraction consisting entirely of 1s and 2s when
  `q = [a_1, …, a_k]` for some nonempty finite list with every `a_i` equal to 1 or 2;
  as in the OEIS program, a trailing 1 is allowed.
* `d` is such a denominator when `q.den = d` for some such `q`, where `q.den` is the
  denominator of `q` written in lowest terms.
* The sequence A228803 lists, in increasing order, the positive integers `d` that are
  such a denominator (1, 2, 3, 4, 5, 7, 8, 10, …). The entry is related to Zaremba's
  conjecture (see the OEIS comment by Charles R Greathouse IV, Sep 12 2013, on the
  complement A228804): the literal claim that every positive integer occurs fails for
  small values (6, 9, 14, 16 … are missing), so the claim associated with the entry is
  the eventual one: every sufficiently large positive integer is a term of A228803,
  i.e. is the denominator of a rational number having a continued fraction consisting
  entirely of 1s and 2s. This is the same eventual statement as the merged
  `statements/oeis-a228804.lean`, phrased here as membership in A228803.
-/

namespace OMA.S_oeis_a228803

/-- The value of the finite continued fraction `[a_1, …, a_k]` for a nonempty list,
`a_1 + 1/(a_2 + 1/(… + 1/a_k))`; `0` for the empty list. -/
def cfValue : List ℕ → ℚ
  | [] => 0
  | [a] => (a : ℚ)
  | a :: b :: as => (a : ℚ) + (cfValue (b :: as))⁻¹

/-- `L` is a nonempty finite continued fraction consisting entirely of 1s and 2s. -/
def IsOneTwo (L : List ℕ) : Prop :=
  L ≠ [] ∧ ∀ a ∈ L, a = 1 ∨ a = 2

/-- `d` is a denominator of a rational number having a continued fraction consisting
entirely of 1s and 2s. -/
def IsDenominator (d : ℕ) : Prop :=
  ∃ L : List ℕ, IsOneTwo L ∧ (cfValue L).den = d

/-- Membership in A228803: the positive integers that are such a denominator. -/
def InA228803 (n : ℕ) : Prop :=
  0 < n ∧ IsDenominator n

/-- The statement associated with A228803, related to Zaremba's conjecture: every
sufficiently large positive integer is a term of A228803, i.e. is the denominator of a
rational number having a continued fraction consisting entirely of 1s and 2s. -/
theorem main : ∃ N : ℕ, ∀ d : ℕ, N ≤ d → InA228803 d := by
  sorry

end OMA.S_oeis_a228803
