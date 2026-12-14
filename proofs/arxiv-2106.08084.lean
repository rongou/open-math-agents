import OMAStatements.S_arxiv_2106_08084
import Mathlib
open MeasureTheory Metric Filter Set
open scoped Topology
open OMA.S_arxiv_2106_08084
private lemma mc (d : ℕ) : MeasurableSet (cube d) := by
  unfold cube
  rw [setOf_forall]
  exact MeasurableSet.iInter (fun i => measurableSet_Icc.preimage (by fun_prop : Measurable (fun x : Space d => x i)))

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_08084.main := by
  intro d f hf
  classical
  let g := (cube d).indicator f
  have hg : Integrable g := (integrable_indicator_iff (mc d)).2 hf
  have H := (IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure (Space d)) 1).ae_tendsto_average_norm_sub hg.locallyIntegrable
  apply (ae_restrict_iff' (mc d)).2
  filter_upwards [H] with x hx hxc
  have hp : LebesguePointOnCube f x := by
    apply hx.comp
    apply IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt
    · exact tendsto_id
    · filter_upwards [self_mem_nhdsWithin] with j hj
      simpa using (le_of_lt (show 0 < j from hj))
  refine ⟨hp, ?_⟩
  intro E hE h
  obtain ⟨a,r,ha,hr,hs⟩ := h
  have hr' : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hr,Eventually.of_forall fun n => (hs n).1⟩
  have hlim := hp.comp hr'
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) _ (show Tendsto (fun n => (⨍ y in closedBall x (r n), ‖g y - g x‖ ∂volume) / a) atTop (𝓝 0) by simpa using hlim.div_const a)
  intro n
  let B := closedBall x (r n)
  have hEB : E n ⊆ B := (hs n).2.1.trans ball_subset_closedBall
  have hm : a * volume.real B ≤ volume.real (E n) := by
    simpa [B, Measure.real, Measure.addHaar_closedBall_eq_addHaar_ball] using (hs n).2.2
  have hb : 0 < volume.real B := ENNReal.toReal_pos (measure_closedBall_pos volume x (hs n).1).ne' (measure_closedBall_lt_top.ne)
  have he := lt_of_lt_of_le (mul_pos ha hb) hm
  have hfin : volume (E n) ≠ ⊤ := ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hEB)
  haveI : IsFiniteMeasure (volume.restrict (E n)) := ⟨by simpa using hfin.lt_top⟩

  have hfE := hf.mono_set (hE n).2
  change ‖(⨍ y in E n, f y) - f x‖ ≤ (⨍ y in B, ‖g y - g x‖) / a
  simp only [average_eq, measureReal_restrict_apply_univ, smul_eq_mul]
  rw [show (volume.real (E n))⁻¹ * (∫ y in E n, f y) - f x = (volume.real (E n))⁻¹ * (∫ y in E n, f y - f x) by rw [integral_sub hfE (integrable_const _),setIntegral_const,smul_eq_mul]; field_simp]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr he)]
  have h1 := norm_integral_le_integral_norm (μ := volume.restrict (E n)) (fun y => f y - f x)
  have h2 : (∫ y in E n, ‖f y - f x‖) = ∫ y in E n, ‖g y - g x‖ := by
    apply setIntegral_congr_fun (hE n).1
    intro y hy
    simp [g,indicator_of_mem hxc,indicator_of_mem ((hE n).2 hy)]
  haveI : IsFiniteMeasure (volume.restrict B) := ⟨by simpa [B] using (measure_closedBall_lt_top (μ := volume) (x := x) (r := r n))⟩
  have h3 := setIntegral_mono_set (μ := volume) ((hg.integrableOn.sub (integrable_const (g x))).norm : IntegrableOn _ B volume) (Eventually.of_forall fun y => norm_nonneg (g y - g x)) (Eventually.of_forall hEB)
  rw [Real.norm_eq_abs, h2] at h1
  have h4 := h1.trans h3
  have h5 : 0 ≤ ∫ y in B, ‖g y - g x‖ := integral_nonneg fun y => norm_nonneg _
  field_simp [ne_of_gt he,ne_of_gt hb,ne_of_gt ha]
  have hh := mul_le_mul hm h4 (abs_nonneg _) he.le
  simp only [Pi.sub_apply, mul_comm, mul_left_comm, mul_assoc] at hh ⊢
  convert hh using 4 <;> try rfl <;> trace_state
