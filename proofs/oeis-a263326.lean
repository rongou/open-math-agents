import OMAStatements.S_oeis_a263326

open OMA.S_oeis_a263326

-- Counterexample of T. Adamczewski (OEIS Open, arXiv:2608.11941, Appendix A; recorded in OEIS A263326):
-- for k = 31, s = 1 the sums at n = 5 and n = 1829 = 31 * 59 coincide:
-- 1/32 + 1/36 = 17/288 = 1/32 + 1/62 + 1/90 + 1/1860, so the fractional parts are not distinct.

set_option maxRecDepth 8192 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a263326.main) := by
  intro h
  have collision : shiftedDivisorSum 31 1 5 = shiftedDivisorSum 31 1 1829 := by decide +kernel
  have injective := (h 31 1 (by decide) (by decide)).1
  exact (by decide : (5 : ℕ) ≠ 1829) (injective (by decide : 5 ∈ Set.Ioi (0 : ℕ))
    (by decide : 1829 ∈ Set.Ioi (0 : ℕ)) (congrArg Int.fract collision))
