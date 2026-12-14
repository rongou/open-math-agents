import OMAStatements.S_mo_496092
import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal Topology
open OMA.S_mo_496092

namespace OMA_Helpers

noncomputable def axis : Space 1 ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (EuclideanSpace.equiv (ι := Fin 1) (𝕜 := ℝ)).toLinearEquiv.trans
    (LinearEquiv.funUnique (Fin 1) ℝ ℝ)
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, Real.norm_eq_abs, abs_abs]

noncomputable def weight (x : Space 1) : ℝ := Real.exp (axis x)

noncomputable def mass : Measure (Space 1) := weightedVolume weight

lemma ray_mass (s : Set ℝ) (hs : MeasurableSet s) :
    mass (axis ⁻¹' s) = ∫⁻ t in s, ENNReal.ofReal (Real.exp t) := by
  rw [mass, weightedVolume, withDensity_apply _ (axis.continuous.measurable hs)]
  change (∫⁻ x in axis ⁻¹' s, ENNReal.ofReal (Real.exp (axis x))) = _
  simpa only [axis.surjective.image_preimage] using
    (axis.measurePreserving.setLIntegral_comp_emb axis.toMeasurableEquiv.measurableEmbedding
      (fun t => ENNReal.ofReal (Real.exp t)) (axis ⁻¹' s))

lemma left_mass (t : ℝ) : mass (axis ⁻¹' Iic t) = ENNReal.ofReal (Real.exp t) := by
  rw [ray_mass _ measurableSet_Iic, ← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_exp_Iic t) (ae_of_all _ fun x => (Real.exp_pos x).le), integral_exp_Iic]

lemma boundary_one (x : Space 1) : boundaryMeasure 1 {x} = 1 := by
  simp [boundaryMeasure]
  change volume (Metric.ball (0 : Space 0) ((2 : ℝ)⁻¹)) = 1
  have hb : Metric.ball (0 : Space 0) ((2 : ℝ)⁻¹) = univ := by
    ext y
    rw [Subsingleton.elim y 0]
    simp
  rw [hb, ← (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
    (s := univ) MeasurableSet.univ]
  simp [volume_pi]

lemma cheeger_pos : 1 ≤ cheeger weight := by
  change 1 ≤ sInf _
  refine le_sInf ?_
  rintro r ⟨U, hU, _, hpos, hfin, rfl⟩
  change 0 < min (mass U) (mass Uᶜ) at hpos
  change min (mass U) (mass Uᶜ) < ⊤ at hfin
  apply (ENNReal.le_div_iff_mul_le (Or.inl hpos.ne') (Or.inl hfin.ne)).2
  rw [one_mul]
  let a := ∫⁻ x in frontier U, ENNReal.ofReal (weight x) ∂boundaryMeasure 1
  let m := min (mass U) (mass Uᶜ)
  change m ≤ a
  by_contra! h
  obtain ⟨b, hl, hr⟩ := exists_between h
  have hb : b ≠ ⊤ := (hr.trans hfin).ne
  let t := Real.log b.toReal
  have ht : ENNReal.ofReal (Real.exp t) = b := by
    rw [Real.exp_log (ENNReal.toReal_pos (bot_le.trans_lt hl).ne' hb),
      ENNReal.ofReal_toReal hb]
  rw [← ht] at hl hr
  have hd : axis ⁻¹' Ioi t ⊆ (frontier U)ᶜ := by
    intro x hx hx'
    have hm : ENNReal.ofReal (weight x) ≤ a := by
      have hh := lintegral_mono_set (μ := boundaryMeasure 1)
        (f := fun y => ENNReal.ofReal (weight y))
        (singleton_subset_iff.mpr hx')
      simpa only [lintegral_singleton, boundary_one, mul_one] using hh
    exact (not_lt_of_ge hm) (hl.trans_le
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hx.le)))
  have hc : IsPreconnected (axis ⁻¹' Ioi t) := by
    change IsPreconnected (axis.toEquiv ⁻¹' Ioi t)
    rw [← axis.toEquiv.image_symm_eq_preimage]
    exact isPreconnected_Ioi.image _ axis.symm.continuous.continuousOn
  have hd' : axis ⁻¹' Ioi t ⊆ interior U ∪ interior Uᶜ := by
    rwa [← compl_frontier_eq_union_interior]
  have hdis : Disjoint (interior U) (interior Uᶜ) :=
    disjoint_compl_right.mono interior_subset interior_subset
  rcases hc.subset_or_subset isOpen_interior isOpen_interior hdis hd' with h₁ | h₂
  · have hs : Uᶜ ⊆ axis ⁻¹' Iic t := by
      intro x hx
      change axis x ≤ t
      exact le_of_not_gt fun hxt => hx (interior_subset (h₁ hxt))
    exact (not_lt_of_ge (min_le_right _ _ |>.trans ((measure_mono hs).trans_eq (left_mass t)))) hr
  · have hs : U ⊆ axis ⁻¹' Iic t := by
      intro x hx
      change axis x ≤ t
      exact le_of_not_gt fun hxt => (interior_subset (h₂ hxt)) hx
    exact (not_lt_of_ge (min_le_left _ _ |>.trans ((measure_mono hs).trans_eq (left_mass t)))) hr

lemma test_zero {φ : Space 1 → ℝ} (hd : ContDiff ℝ ⊤ φ) (hc : HasCompactSupport φ) :
    φ = 0 := by
  have hn : tsupport φ ≠ univ := by
    intro he
    exact noncompact_univ (Space 1) (he ▸ hc)
  obtain ⟨x, _, hx⟩ := Set.exists_of_ssubset (ssubset_univ_iff.mpr hn)
  have hz : φ =ᶠ[𝓝 x] (0 : Space 1 → ℝ) := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds
      (show x ∈ (tsupport φ)ᶜ from hx)] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact AnalyticOnNhd.eq_of_eventuallyEq (fun y _ => hd.contDiffAt.analyticAt)
    analyticOnNhd_const hz

end OMA_Helpers

open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496092.main) := by
  intro h
  have hw : ContDiff ℝ ⊤ weight := by
    unfold weight
    fun_prop
  let A := axis ⁻¹' Iic (0 : ℝ)
  let B := axis ⁻¹' Iic (1 : ℝ)
  have hmA : MeasurableSet A := axis.continuous.measurable measurableSet_Iic
  have hmB : MeasurableSet B := axis.continuous.measurable measurableSet_Iic
  have hA : mass A = 1 := by simpa [A] using left_mass 0
  have hB : mass B = ENNReal.ofReal (Real.exp 1) := left_mass 1
  let f := A.indicator (fun _ => Real.exp 1) - B.indicator (fun _ => (1 : ℝ))
  have hfA (p : ℝ≥0∞) : MemLp (A.indicator (fun _ => Real.exp 1)) p mass :=
    memLp_indicator_const p hmA _ (Or.inr (by simp [hA]))
  have hfB (p : ℝ≥0∞) : MemLp (B.indicator (fun _ => (1 : ℝ))) p mass :=
    memLp_indicator_const p hmB _ (Or.inr (by simp [hB]))
  have hf (p : ℝ≥0∞) : MemLp f p mass := (hfA p).sub (hfB p)
  have hz : (∫ x, f x ∂mass) = 0 := by
    change (∫ x, A.indicator (fun _ => Real.exp 1) x -
      B.indicator (fun _ => (1 : ℝ)) x ∂mass) = 0
    rw [integral_sub (memLp_one_iff_integrable.mp (hfA 1))
      (memLp_one_iff_integrable.mp (hfB 1)),
      integral_indicator_const _ hmA, integral_indicator_const _ hmB]
    simp [Measure.real, hA, hB, (Real.exp_pos _).le]
  have hp : 0 < ∫ x, (f x) ^ 2 ∂mass := by
    refine (integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) (hf 2).integrable_sq).2 ?_
    have hs : A ⊆ Function.support (fun x => (f x) ^ 2) := by
      intro x hx
      have hx' : x ∈ B := (show axis x ≤ 0 from hx).trans zero_le_one
      have he : 1 < Real.exp 1 := by simp
      simp [f, hx, hx', sub_ne_zero.mpr he.ne']
    exact (show 0 < mass A by simp [hA]).trans_le (measure_mono hs)
  have hk : IsWeakGradient f (0 : Space 1 → Space 1) := by
    intro φ hd hc i
    rw [test_zero hd hc]
    simp
  have H := h 1 (by decide) weight hw (fun x => Real.exp_pos _) 1 zero_le_one
    (by simpa using cheeger_pos) f 0 (hf 1) (hf 2) (by simp) hk hz
  change (1 : ℝ) ^ 2 / 4 * (∫ x, (f x) ^ 2 ∂mass) ≤ _ at H
  simp at H
  linarith only [H, hp]
