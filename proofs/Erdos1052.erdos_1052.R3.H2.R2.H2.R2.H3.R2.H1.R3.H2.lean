import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R3
import Mathlib
/-! Shorter proof of this step, refiled from the closed amarkowski999 batches. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R3.H2 := by
  intro P e
  have hne : ∀ p ∈ P, 1 + p ^ e p ≠ 0 := fun p _ => by positivity
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply, Finset.card_eq_sum_ones]
  refine (Finset.sum_le_sum fun p hp => ?_).trans
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  have hp' := (Finset.mem_filter.mp hp).2
  have h3 : 3 ∣ 1 + p ^ e p := by
    have h1 : p + 1 ∣ p ^ e p + 1 ^ e p := hp'.2.nat_add_dvd_pow_add_pow p 1
    have h2 : 3 ∣ p + 1 := by omega
    rw [one_pow] at h1
    rw [add_comm]
    exact h2.trans h1
  exact (Nat.prime_three.dvd_iff_one_le_factorization (hne p
    (Finset.mem_filter.mp hp).1)).mp h3
