import OMAStatements.S_mo_240347

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace OMA.Disproof
open OMA.S_mo_240347

noncomputable def step (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

lemma step_mono : Monotone step := by
  intro a b h; unfold step
  split_ifs with h1 h2 h2 <;> first | (exfalso; exact h2 (le_trans h1 h)) | norm_num

lemma reg_zero : Regular (fun _ => (0:ℝ)) := by
  refine ⟨⟨0, 0, fun _ => ⟨le_rfl, le_rfl⟩⟩, ?_, ∅, 0, fun a b _ => ?_⟩
  · exact (monotone_const : Monotone (fun _ : ℝ => (0:ℝ))).monotoneOn _ |>.locallyBoundedVariationOn
  · exact (LipschitzWith.const 0).lipschitzOnWith

lemma reg_step : Regular step := by
  refine ⟨⟨0, 1, fun x => ?_⟩, (step_mono.monotoneOn _).locallyBoundedVariationOn, {0}, 0, fun a b hd => ?_⟩
  · unfold step; split_ifs <;> norm_num
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have h0 : (0:ℝ) ∉ Icc a b := fun h => (Set.disjoint_left.mp hd h) (by simp)
    have : step x = step y := by
      unfold step
      by_cases h1 : 0 ≤ x <;> by_cases h2 : 0 ≤ y <;> simp only [h1, h2, if_true, if_false]
      · exact absurd ⟨by linarith [hy.1], by linarith [hx.2]⟩ h0
      · exact absurd ⟨by linarith [hx.1], by linarith [hy.2]⟩ h0
    simp [this]

noncomputable def cpath (x : ℝ) : Path := ContinuousMap.const _ x

noncomputable def P (x : ℝ) : Measure Path := Measure.dirac (cpath x)

lemma law (x : ℝ) : DiffusionLaw (fun _ => 0) (fun _ => 0) x (P x) := by
  refine ⟨by unfold P; infer_instance, ?_, ?_⟩
  · unfold P; rw [ae_dirac_eq]; simp [cpath]
  · intro g _ _ s t _ A _
    apply integral_eq_zero_of_ae
    apply ae_restrict_of_ae
    unfold P; rw [ae_dirac_eq]
    simp [cpath, generator]

lemma value_eq (x : ℝ) : value P 1 step x = step x := by
  unfold value P
  rw [integral_dirac]
  simp only [cpath, ContinuousMap.const_apply, neg_mul, one_mul]
  rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]

end OMA.Disproof

open OMA.Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_240347.main) := by
  intro h
  have hc := h _ _ step P 1 reg_zero reg_zero reg_step law one_pos
  have hv : OMA.S_mo_240347.value P 1 step = step := funext value_eq
  rw [hv] at hc
  have t1 : Tendsto step (𝓝[<] 0) (𝓝 (step 0)) := (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have t2 : Tendsto step (𝓝[<] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp [step, not_le.mpr (show y < 0 from hy)]
  have := tendsto_nhds_unique t1 t2
  simp [step] at this
