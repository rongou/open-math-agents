import OMAStatements.S_mo_472038
import Mathlib
open OMA.S_mo_472038 Filter Topology MeasureTheory
private theorem boundedF (f : F) : ∃ r : ℝ, ∀ w, ‖f.val w‖ ≤ r := by
  obtain ⟨f,hf⟩ := f
  change ∃ r : ℝ, ∀ w, ‖f w‖ ≤ r
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨μ,hμ,rfl⟩ | ⟨g,hg,rfl⟩
    · refine ⟨μ.real Set.univ, fun w => ?_⟩
      apply (norm_integral_le_integral_norm _).trans
      simp [Circle.norm_coe]
    · refine ⟨∫ v, ‖g v‖, fun w => ?_⟩
      apply (norm_integral_le_integral_norm _).trans
      simp [Circle.smul_def, Circle.norm_coe]
  | algebraMap r => exact ⟨‖r‖, fun _ => le_rfl⟩
  | add x y hx hy ix iy =>
    obtain ⟨a,ha⟩ := ix
    obtain ⟨b,hb⟩ := iy
    exact ⟨a+b, fun w => (norm_add_le _ _).trans (add_le_add (ha w) (hb w))⟩
  | mul x y hx hy ix iy =>
    obtain ⟨a,ha⟩ := ix
    obtain ⟨b,hb⟩ := iy
    exact ⟨a*b, fun w => (norm_mul_le _ _).trans (mul_le_mul (ha w) (hb w) (norm_nonneg _) ((norm_nonneg _).trans (ha w)))⟩
theorem OMA.solution : type_of% @OMA.S_mo_472038.main := by
  intro U hU
  let V := (U : Filter ℝ)
  let l (f : F) := V.limUnder f.val
  have H (f : F) : Tendsto f.val V (𝓝 (l f)) := by
    obtain ⟨r,hr⟩ := boundedF f
    obtain ⟨z,_,hz⟩ := (ProperSpace.isCompact_closedBall (0:ℂ) r).ultrafilter_le_nhds (U.map f.val) (le_principal_iff.mpr (show ∀ᶠ w in V, f.val w ∈ Metric.closedBall 0 r from Eventually.of_forall (fun w => by simpa using hr w)))
    change Tendsto f.val V (𝓝 z) at hz
    simpa [l,hz.limUnder_eq] using hz
  let L : F →ₐ[ℂ] ℂ := { toFun := l, map_one' := tendsto_nhds_unique (H 1) tendsto_const_nhds, map_zero' := tendsto_nhds_unique (H 0) tendsto_const_nhds, map_add' := fun x y => tendsto_nhds_unique (H (x+y)) ((H x).add (H y)), map_mul' := fun x y => tendsto_nhds_unique (H (x*y)) ((H x).mul (H y)), commutes' := fun z => tendsto_nhds_unique (H _) tendsto_const_nhds }
  refine ⟨L,H,fun f g he => tendsto_nhds_unique (H f) ?_⟩
  rw [show f.val = _ from funext he]
  exact (Real.tendsto_integral_exp_smul_cocompact g).mono_left hU
