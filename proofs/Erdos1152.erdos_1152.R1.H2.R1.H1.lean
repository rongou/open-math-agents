import OMAReductions.R_Erdos1152_erdos_1152_R1_H2_R1
import Mathlib

-- Step Erdos1152.erdos_1152.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1152.erdos_1152.R1.H2.R1
-- Credit: @ehsanmok

open Polynomial Finset

theorem OMA.solution : OMA.R_Erdos1152_erdos_1152_R1_H2_R1.H1 := by
  intro s t hst f p hdeg hs e he w
  have hdeg' : p.degree < (t.card : WithBot ℕ) := by
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : p.natDegree < t.card))
  have hzero : ∑ x ∈ t, p.eval x * w x = 0 := by
    have h := Lagrange.coeff_eq_sum (v := id) Function.injective_id.injOn hdeg'
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg] at h
    exact h ▸ sum_congr rfl fun x _ => by simp [w, div_eq_mul_inv]
  have h1 : ∑ x ∈ t, f x * w x = ∑ x ∈ t \ s, (f x - p.eval x) * w x := by
    have h2 : ∑ x ∈ t, f x * w x = ∑ x ∈ t, (f x - p.eval x) * w x := by
      rw [← sub_zero (∑ x ∈ t, f x * w x), ← hzero, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h2, ← Finset.sum_sdiff hst]
    have h3 : ∑ x ∈ s, (f x - p.eval x) * w x = 0 :=
      sum_eq_zero fun x hx => by simp [hs x hx]
    rw [h3, add_zero]
  rw [h1, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (he x hx) (abs_nonneg _)
