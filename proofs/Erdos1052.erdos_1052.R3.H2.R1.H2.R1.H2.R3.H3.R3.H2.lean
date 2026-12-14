import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3_H3_R3
import Mathlib
/-! Shorter proof of this step, refiled from the closed amarkowski999 batches. -/

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R1.H2.R3.H2
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R3_H3_R3.H2 := by
  intro P e
  have hne : ∀ p ∈ P, (1 + p ^ e p) ≠ 0 := fun p _ => by positivity
  have key : (∏ p ∈ P, (1 + p ^ e p)).factorization 3 = ∑ p ∈ P, (1 + p ^ e p).factorization 3 := by
    rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  rw [key]
  have one_le : ∀ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 1 ≤ (1 + p ^ e p).factorization 3 := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨-, hp3, k, hk⟩ := hp
    have hp2 : p ^ 2 % 3 = 1 := by rw [Nat.pow_mod, hp3]
    have h2 : p ^ (2 * k) % 3 = 1 := by rw [pow_mul, Nat.pow_mod, hp2, one_pow]; norm_num
    have h3 : p ^ (2 * k + 1) % 3 = 2 := by rw [pow_succ, Nat.mul_mod, h2, hp3]
    rw [hk]
    exact Nat.prime_three.factorization_pos_of_dvd (by positivity) (Nat.dvd_of_mod_eq_zero (by omega))
  rw [Finset.card_eq_sum_ones]
  exact (Finset.sum_le_sum one_le).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
