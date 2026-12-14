import OMAStatements.S_arxiv_2610_33897
import Mathlib

open Filter MeasureTheory
open scoped ENNReal Topology
open OMA.S_arxiv_2610_33897

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_33897.main := by
  intro R _ _ _ _ p _ ν h
  let μ : Measure R := ν 0
  have ha (n : ℕ) : ∀ᵐ x ∂μ, optimum p - (n : ℝ≥0∞)⁻¹ ≤ liminf (fun k => occupation p k x) atTop := by
    apply ae_iff.mpr
    apply le_antisymm _ bot_le
    apply ge_of_tendsto' (h (n : ℝ≥0∞)⁻¹ (by simp))
    intro K
    apply le_trans _ (le_iSup (fun m => (ν m : Measure R) {x | ∃ k ≥ K, occupation p k x < optimum p - (n : ℝ≥0∞)⁻¹}) 0)
    apply measure_mono
    intro x hx
    by_contra! hn
    apply hx
    refine le_liminf_of_le (by isBoundedDefault) ?_
    apply eventually_atTop.mpr
    refine ⟨K, fun k hk => le_of_not_gt (fun hh => hn ⟨k,hk,hh⟩)⟩
  haveI : IsProbabilityMeasure μ := (ν 0).property
  obtain ⟨x,hx⟩ := (ae_all_iff.mpr ha).exists
  refine ⟨x, le_antisymm (le_iSup (fun y => liminf (fun k => occupation p k y) atTop) x) ?_⟩
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt (a := (ε : ℝ≥0∞)) (by exact_mod_cast hε.ne')
  exact (tsub_le_iff_right.mp (hx n)).trans (add_le_add le_rfl hn.le)
