import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1
-- Credit: @futurum-dev

/-! Expand the product of 1 + (g_j - 1) over all subsets; the empty subset gives the subtracted 1. The average is
then a sum of fewer than 2^k averages indexed by nonempty subsets, so if each had norm at most eps / 2^k the total
would have norm at most eps. -/

namespace OMA142Expand

open Finset
open scoped BigOperators

lemma expand_aux {ι : Type*} [Fintype ι] (k : ℕ) (χ : ι → ℂ) (g : ι → Fin k → ℂ) (ε : ℝ) (hε : 0 < ε)
    (h : ε < ‖𝔼 z, χ z * ((∏ j : Fin k, g z j) - 1)‖) :
    ∃ U : Finset (Fin k), U.Nonempty ∧ ε / (2 : ℝ) ^ k < ‖𝔼 z, χ z * (∏ j ∈ U, (g z j - 1))‖ := by
  classical
  by_contra! hc
  have e1 : ∀ z, (∏ j : Fin k, g z j) - 1 =
      ∑ t ∈ (univ : Finset (Fin k)).powerset.erase ∅, ∏ j ∈ t, (g z j - 1) := by
    intro z
    have hp := Finset.prod_one_add (f := fun j => g z j - 1) (univ : Finset (Fin k))
    rw [Finset.sum_erase_eq_sub (Finset.mem_powerset.2 (Finset.empty_subset _)), ← hp]
    simp
  have e2 : 𝔼 z, χ z * ((∏ j : Fin k, g z j) - 1) =
      ∑ t ∈ (univ : Finset (Fin k)).powerset.erase ∅, 𝔼 z, χ z * ∏ j ∈ t, (g z j - 1) := by
    simp_rw [e1, Finset.mul_sum]
    exact Finset.expect_sum_comm _ _ _
  rw [e2] at h
  have hb : ‖∑ t ∈ (univ : Finset (Fin k)).powerset.erase ∅, 𝔼 z, χ z * ∏ j ∈ t, (g z j - 1)‖
      ≤ ((univ : Finset (Fin k)).powerset.erase ∅).card • (ε / (2 : ℝ) ^ k) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ (fun t ht => ?_))
    exact hc t (Finset.nonempty_iff_ne_empty.2 (Finset.mem_erase.1 ht).1)
  have hcard : (((univ : Finset (Fin k)).powerset.erase ∅).card : ℝ) ≤ (2 : ℝ) ^ k := by
    have h1 : ((univ : Finset (Fin k)).powerset.erase ∅).card ≤ 2 ^ k := by
      refine (Finset.card_erase_le).trans ?_
      simp
    exact_mod_cast h1
  have hpos : 0 < ε / (2 : ℝ) ^ k := by positivity
  rw [nsmul_eq_mul] at hb
  have h3 : (((univ : Finset (Fin k)).powerset.erase ∅).card : ℝ) * (ε / (2 : ℝ) ^ k)
      ≤ (2 : ℝ) ^ k * (ε / (2 : ℝ) ^ k) := mul_le_mul_of_nonneg_right hcard hpos.le
  have h4 : (2 : ℝ) ^ k * (ε / (2 : ℝ) ^ k) = ε := by field_simp
  linarith

end OMA142Expand

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro k N _ μ χ ε hε h
  exact OMA142Expand.expand_aux k (fun z => χ z)
    (fun z j => ((μ (z.1 + (j.val : ZMod N) * z.2).val : ℝ) : ℂ)) ε hε h
