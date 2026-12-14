import OMAStatements.S_mo_160113
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Support

open MeasureTheory OMA.S_mo_160113

private lemma integrable_abs_inner {n : ℕ} [MeasurableSpace (Sphere n)] [BorelSpace (Sphere n)]
    (μ : Measure (Sphere n)) [IsFiniteMeasure μ] (v : EuclideanSpace ℝ (Fin (n + 1))) :
    Integrable (fun ξ : Sphere n => |@inner ℝ _ _ ξ.1 v|) μ := by
  have hcont : Continuous (fun ξ : Sphere n => |@inner ℝ _ _ ξ.1 v|) :=
    (continuous_subtype_val.inner continuous_const).abs
  refine (integrable_const ‖v‖).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  calc |@inner ℝ _ _ ξ.1 v|
      ≤ ‖ξ.1‖ * ‖v‖ := abs_real_inner_le_norm ξ.1 v
    _ = 1 * ‖v‖ := by rw [mem_sphere_zero_iff_norm.mp ξ.2]
    _ = ‖v‖ := one_mul _

private lemma cosineTransform_eq_zero_iff {n : ℕ}
    [MeasurableSpace (Sphere n)] [BorelSpace (Sphere n)]
    (μ : Measure (Sphere n)) [IsFiniteMeasure μ] (v : EuclideanSpace ℝ (Fin (n + 1))) :
    cosineTransform μ v = 0 ↔ ∀ ξ ∈ μ.support, @inner ℝ _ _ ξ.1 v = 0 := by
  constructor
  · intro h0 ξ hξ
    by_contra hne
    have hae : (fun x : Sphere n => |@inner ℝ _ _ x.1 v|) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun x => abs_nonneg _)
        (integrable_abs_inner μ v)).mp h0
    have hopen : IsOpen {x : Sphere n | @inner ℝ _ _ x.1 v ≠ 0} :=
      isOpen_ne_fun (continuous_subtype_val.inner continuous_const) continuous_const
    have hpos : 0 < μ {x : Sphere n | @inner ℝ _ _ x.1 v ≠ 0} :=
      (Measure.mem_support_iff_forall ξ).mp hξ _ (hopen.mem_nhds hne)
    have hzero : μ {x : Sphere n | @inner ℝ _ _ x.1 v ≠ 0} = 0 := by
      have hsub : {x : Sphere n | @inner ℝ _ _ x.1 v ≠ 0} ⊆
          {x : Sphere n | |@inner ℝ _ _ x.1 v| ≠ 0} := by
        intro x hx
        exact abs_ne_zero.mpr hx
      exact measure_mono_null hsub (by simpa [Filter.EventuallyEq, ae_iff] using hae)
    exact hpos.ne' hzero
  · intro hsupp
    have hae : (fun x : Sphere n => |@inner ℝ _ _ x.1 v|) =ᵐ[μ] 0 := by
      filter_upwards [Measure.support_mem_ae] with x hx
      simp [hsupp x hx]
    rw [cosineTransform, integral_congr_ae hae]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_160113.main := by
  intro n _ _ μ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    exact integral_nonneg fun ξ => abs_nonneg _
  · intro c v
    simp only [cosineTransform, inner_smul_right, abs_mul, integral_const_mul]
  · intro v w
    calc cosineTransform μ (v + w)
        = ∫ ξ, |@inner ℝ _ _ ξ.1 v + @inner ℝ _ _ ξ.1 w| ∂μ := by
          simp only [cosineTransform, inner_add_right]
      _ ≤ ∫ ξ, (|@inner ℝ _ _ ξ.1 v| + |@inner ℝ _ _ ξ.1 w|) ∂μ := by
          refine integral_mono (by
            have h := integrable_abs_inner μ (v + w)
            simpa only [inner_add_right] using h)
            ((integrable_abs_inner μ v).add (integrable_abs_inner μ w))
            fun ξ => abs_add_le _ _
      _ = cosineTransform μ v + cosineTransform μ w :=
          integral_add (integrable_abs_inner μ v) (integrable_abs_inner μ w)
  · constructor
    · intro hnorm v hv
      by_contra h
      push Not at h
      exact hv (hnorm v ((cosineTransform_eq_zero_iff μ v).mpr h))
    · intro hsupp v hv
      by_contra hvne
      obtain ⟨ξ, hξ, hne⟩ := hsupp v hvne
      exact hne ((cosineTransform_eq_zero_iff μ v).mp hv ξ hξ)
