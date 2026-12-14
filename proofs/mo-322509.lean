import OMAStatements.S_mo_322509
import Mathlib
open MeasureTheory Set OMA.S_mo_322509
private theorem mass : m Set.univ = 1 := by simp [m, Real.volume_Ioo]
private noncomputable instance : IsProbabilityMeasure m := ⟨mass⟩
private noncomputable instance : IsProbabilityMeasure area := by unfold area; infer_instance
private lemma bound {w c : ℝ} {h : Bool} (hw : 0 < w) (hc : 0 ≤ c)
    (hrel : (if h then w*c else c) = 1) {r : Density} (hr : Adm w h r) : c^2 ≤ ∫ p, r p ^ 2 ∂area := by
  obtain ⟨hm, hn, hi, hl⟩ := hr
  have hr2 : MemLp r 2 area := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hi
  have hr1 := hr2.integrable (by norm_num : (1:ENNReal) ≤ 2)
  have hmem : ∀ᵐ x ∂m, x ∈ I := by apply ae_restrict_mem; exact measurableSet_Ioo
  have hav : c ≤ ∫ p, r p ∂area := by
    cases h with
    | false =>
      simp only [Bool.false_eq_true, if_false] at hl hrel
      rw [area, integral_prod _ hr1]
      calc c = ∫ _ : ℝ, c ∂m := by simp
           _ ≤ _ := integral_mono_ae (integrable_const _) hr1.integral_prod_left (hmem.mono fun x hx => by simpa [hrel] using hl x hx)
    | true =>
      simp only [if_true] at hl hrel
      rw [area, integral_prod_symm _ hr1]
      calc c = ∫ _ : ℝ, c ∂m := by simp
           _ ≤ _ := integral_mono_ae (integrable_const _) hr1.integral_prod_right (hmem.mono fun x hx => by have := hl x hx; nlinarith)
  have hz := integral_nonneg (μ := area) (fun p => by simpa using sq_nonneg (r p - c))
  have id : (fun p => (r p - c)^2) = (fun p => r p^2 - (2*c)*r p + c^2) := by funext p; ring
  have hh : Integrable (fun p => r p^2 - 2*c*r p) area := hi.sub (hr1.const_mul (2*c))
  rw [id, integral_add hh (integrable_const (c^2)), integral_sub hi (hr1.const_mul (2*c)), integral_const_mul] at hz
  simp at hz
  nlinarith [mul_nonneg hc (sub_nonneg.mpr hav)]
private lemma extc (w c : ℝ) (h : Bool) (hw : 0 < w) (hc : 0 ≤ c) (he : (if h then w*c else c) = 1) : Extr w h (fun _ => c) := by
  constructor
  · refine ⟨measurable_const, fun _ _ => hc, integrable_const _, ?_⟩
    cases h <;> simp_all
  · intro q hq
    have := bound hw hc he hq
    simpa [energy] using mul_le_mul_of_nonneg_left this hw.le
theorem OMA.solution : type_of% @OMA.S_mo_322509.main := by
  have a := extc 1 1 true (by norm_num) (by norm_num) (by norm_num)
  have b := extc 1 1 false (by norm_num) (by norm_num) (by norm_num)
  have c := extc 2 (1/2) true (by norm_num) (by norm_num) (by norm_num)
  have d := extc 2 1 false (by norm_num) (by norm_num) (by norm_num)
  refine ⟨a,b,c,d, ?_⟩
  rintro ⟨r, hr, hs⟩
  have h₁ := hr.2 _ c.1
  have h₂ := d.2 _ hs.1
  simp [energy] at h₁ h₂
  linarith
