import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-! The unitary divisor sum expressed as a product over prime powers. -/

open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_eq_prod sum_udiv_eq_sum_proper_add)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro n
  -- The product formula for all unitary divisors was formalized by @adammcarter.
  have hsum (hn : 0 < n) :
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
        (∑ d ∈ Erdos1052.properUnitaryDivisors n, d) + n :=
    (sum_udiv_eq_prod hn.ne').symm.trans (sum_udiv_eq_sum_proper_add hn.ne')
  constructor
  · rintro ⟨hs, hn⟩
    exact ⟨hn, by rw [hsum hn, hs, two_mul]⟩
  · rintro ⟨hn, hp⟩
    rw [hsum hn, two_mul] at hp
    exact ⟨Nat.add_right_cancel hp, hn⟩
