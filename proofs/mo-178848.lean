import OMAStatements.S_mo_178848
import Mathlib

namespace OMA.W272

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

noncomputable def bb (s : ℝ) : ℝ := (Ioc (0:ℝ) 1).indicator (fun s => s ^ (-(1/2:ℝ))) s

lemma bb_meas : Measurable bb :=
  (Measurable.pow_const measurable_id _).indicator measurableSet_Ioc

lemma bb_integrable : Integrable bb := by
  unfold bb
  rw [integrable_indicator_iff measurableSet_Ioc]
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  exact (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by norm_num)

lemma bb_nonneg (s : ℝ) : 0 ≤ bb s := by
  unfold bb
  by_cases h : s ∈ Ioc (0:ℝ) 1
  · rw [indicator_of_mem h]; exact Real.rpow_nonneg h.1.le _
  · rw [indicator_of_notMem h]

lemma bb_int (t : ℝ) (ht : 0 ≤ t) : ∫ s in Ioc 0 t, bb s = 2 * Real.sqrt (min t 1) := by
  unfold bb
  rw [setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc, max_self,
    ← intervalIntegral.integral_of_le (le_min ht zero_le_one), integral_rpow (Or.inl (by norm_num))]
  rw [Real.zero_rpow (by norm_num), Real.sqrt_eq_rpow]
  norm_num
  ring

lemma lint_inf (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∫⁻ s in Ioc 0 ε, ‖bb s‖ₑ ^ (2:ℝ) = ∞ := by
  have heq : ∫⁻ s in Ioc 0 ε, ‖bb s‖ₑ ^ (2:ℝ) = ∫⁻ s in Ioc 0 ε, ‖s⁻¹‖ₑ := by
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have hs1 : s ∈ Ioc (0:ℝ) 1 := ⟨hs.1, hs.2.trans hε1⟩
    simp only [bb, indicator_of_mem hs1]
    rw [ENNReal.rpow_two, ← enorm_pow, ← Real.rpow_natCast, ← Real.rpow_mul hs.1.le]
    norm_num [Real.rpow_neg_one]
  rw [heq]
  by_contra h
  have hi : IntegrableOn (fun s : ℝ => s⁻¹) (Ioc 0 ε) :=
    ⟨(measurable_inv).aestronglyMeasurable, lt_top_iff_ne_top.2 h⟩
  have hii : IntervalIntegrable (fun s : ℝ => s⁻¹) volume 0 ε :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hε.le).2 hi
  rw [intervalIntegrable_inv_iff] at hii
  rcases hii with h0 | h0
  · exact hε.ne h0
  · exact h0 (Set.left_mem_uIcc)

noncomputable def DD : OMA.S_mo_178848.Decomposition Unit (Measure.dirac ()) where
  filtration := ⊥
  M := 0
  A := fun t _ => 2 * Real.sqrt (min (t:ℝ) 1)
  b := fun s _ => bb s
  local_martingale := Locally.of_prop (martingale_zero ℝ _ _)
  continuous_M := ae_of_all _ (fun _ => continuous_const)
  adapted_A := fun _ => stronglyMeasurable_const
  continuous_A := ae_of_all _ (fun _ => by fun_prop)
  finite_variation_A := ae_of_all _ (fun _ => by
    refine MonotoneOn.boundedVariationOn (C := 2) ?_ ?_
    · intro x _ y _ hxy
      dsimp only
      gcongr
    · intro x _
      rw [abs_of_nonneg (by positivity)]
      have : Real.sqrt (min (x:ℝ) 1) ≤ 1 := by
        rw [Real.sqrt_le_one]; exact min_le_right _ _
      linarith)
  measurable_b := bb_meas.comp measurable_fst
  integrable_b := ae_of_all _ (fun _ => bb_integrable.integrableOn)
  integral_A := ae_of_all _ (fun _ t => (bb_int t t.2).symm)

lemma key (t : Option NNReal) (ht : ∀ u, t = some u → 0 < u) (allM : Bool) :
    OMA.S_mo_178848.HasCounterexample t allM := by
  refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, DD, 2, by norm_num, ?_, Or.inl ?_⟩
  · intro r hr _
    rw [lintegral_dirac]
    exact ENNReal.rpow_lt_top_of_nonneg (by linarith) enorm_ne_top
  · intro h
    obtain ⟨ω, hω⟩ := h.exists
    obtain ⟨ε, hε, hε1, hsub⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ Ioc 0 ε ⊆ OMA.S_mo_178848.timeSet t := by
      cases t with
      | none => exact ⟨1, one_pos, le_rfl, Ioc_subset_Ioi_self⟩
      | some u =>
        have hu := ht u rfl
        refine ⟨min (u:ℝ) 1, lt_min (by exact_mod_cast hu) one_pos, min_le_right _ _, ?_⟩
        exact Ioc_subset_Ioc le_rfl (min_le_left _ _)
    have h1 := lint_inf ε hε hε1
    have h2 : ∫⁻ s in Ioc 0 ε, ‖bb s‖ₑ ^ (2:ℝ) ≤
        ∫⁻ s in OMA.S_mo_178848.timeSet t, ‖DD.b s ω‖ₑ ^ (2:ℝ) :=
      lintegral_mono_set hsub
    rw [h1, top_le_iff] at h2
    rw [h2] at hω
    exact lt_irrefl _ hω

end OMA.W272

theorem OMA.solution : type_of% @OMA.S_mo_178848.main := by
  intro t ht
  exact ⟨OMA.W272.key t ht false, OMA.W272.key t ht true⟩
