import OMAReductions.R_mo_390388_R1
import Mathlib

/-!
# Gauss's quadratic transformation of the complete elliptic integral

We prove hypothesis `H1` of reduction `mo-390388.R1`: for `0 < b ≤ a`,
`J a b = J ((a + b) / 2) (√(a * b))`, where
`J a b = (2 / π) ∫₀^{π/2} dt / √(b² + (a² - b²) cos² t)`.

The proof is Newman's two substitutions.

* The tangent substitution `x = b tan t` turns the integral over `(0, π / 2)` into
  `T a b = ∫₀^∞ dx / √((x² + a²)(x² + b²))`.
* The substitution `x = (t - a b / t) / 2` maps `(0, ∞)` onto `ℝ`, and turns
  `∫_ℝ dx / √((x² + m²)(x² + g²))` with `m = (a + b) / 2`, `g = √(a b)` into `2 T a b`;
  by evenness the left side is `2 T m g`.
-/

namespace OMA390388H1

open Real MeasureTheory Set

/-- The integrand `1 / √((x² + p²)(x² + q²))` of the integral over `(0, ∞)`. -/
noncomputable def F (p q : ℝ) (x : ℝ) : ℝ := (√((x ^ 2 + p ^ 2) * (x ^ 2 + q ^ 2)))⁻¹

/-- The tangent substitution `x = b tan t`. -/
lemma tan_subst (a b : ℝ) (hb : 0 < b) :
    ∫ t in (0 : ℝ)..π / 2, (√(b ^ 2 + (a ^ 2 - b ^ 2) * cos t ^ 2))⁻¹ =
      ∫ x in Ioi (0 : ℝ), F a b x := by
  have himg : (fun θ => b * tan θ) '' Ioo 0 (π / 2) = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
      exact mul_pos hb (tan_pos_of_pos_of_lt_pi_div_two h0 h1)
    · intro hx
      have hx : 0 < x := hx
      refine ⟨arctan (x / b), ⟨arctan_pos.mpr (div_pos hx hb), arctan_lt_pi_div_two _⟩, ?_⟩
      simp only [tan_arctan]
      field_simp
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) (π / 2),
      HasDerivWithinAt (fun θ => b * tan θ) (b * (1 / cos θ ^ 2)) (Ioo 0 (π / 2)) θ := by
    intro θ hθ
    have hc : cos θ ≠ 0 :=
      (cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩).ne'
    exact ((hasDerivAt_tan hc).const_mul b).hasDerivWithinAt
  have hinj : InjOn (fun θ => b * tan θ) (Ioo 0 (π / 2)) := by
    intro x hx y hy hxy
    have hx' : x ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hx.1, pi_pos], hx.2⟩
    have hy' : y ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hy.1, pi_pos], hy.2⟩
    exact strictMonoOn_tan.injOn hx' hy' (mul_left_cancel₀ hb.ne' hxy)
  have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj (F a b)
  rw [himg] at hcv
  rw [hcv, intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have hsc := sin_sq_add_cos_sq θ
  set k := b / cos θ ^ 2 with hk
  have hkpos : 0 < k := by rw [hk]; exact div_pos hb (pow_pos hc 2)
  have hk0 : k ≠ 0 := hkpos.ne'
  have hprod : ((b * tan θ) ^ 2 + a ^ 2) * ((b * tan θ) ^ 2 + b ^ 2) =
      k ^ 2 * (b ^ 2 + (a ^ 2 - b ^ 2) * cos θ ^ 2) := by
    rw [hk, tan_eq_sin_div_cos]
    field_simp
    linear_combination (a ^ 2 * cos θ ^ 2 + b ^ 2 * sin θ ^ 2 + b ^ 2) * hsc
  have hQ : 0 < b ^ 2 + (a ^ 2 - b ^ 2) * cos θ ^ 2 := by
    have : b ^ 2 + (a ^ 2 - b ^ 2) * cos θ ^ 2 = b ^ 2 * sin θ ^ 2 + a ^ 2 * cos θ ^ 2 := by
      linear_combination -b ^ 2 * hsc
    rw [this]
    have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])
    exact add_pos_of_pos_of_nonneg (mul_pos (pow_pos hb 2) (pow_pos hs 2)) (by positivity)
  have hsQ : 0 < √(b ^ 2 + (a ^ 2 - b ^ 2) * cos θ ^ 2) := Real.sqrt_pos.mpr hQ
  have hsQ0 := hsQ.ne'
  have hderk : b * (1 / cos θ ^ 2) = k := by rw [hk]; ring
  simp only [F, smul_eq_mul]
  rw [hprod, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hkpos.le, hderk, abs_of_pos hkpos]
  field_simp

/-- The substitution `x = (t - a b / t) / 2` (Landen's transformation in Newman's form). -/
lemma landen (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ x in Ioi (0 : ℝ), F ((a + b) / 2) (√(a * b)) x = ∫ x in Ioi (0 : ℝ), F a b x := by
  have hab : 0 < a * b := mul_pos ha hb
  have hg2 : √(a * b) ^ 2 = a * b := Real.sq_sqrt hab.le
  set φ : ℝ → ℝ := fun t => (t - a * b * t⁻¹) / 2 with hφ
  set φ' : ℝ → ℝ := fun t => (1 - a * b * -(t ^ 2)⁻¹) / 2 with hφ'
  have himg : φ '' Ioi 0 = univ := by
    ext x
    simp only [mem_image, mem_Ioi, mem_univ, iff_true]
    have hs : √(x ^ 2 + a * b) ^ 2 = x ^ 2 + a * b := Real.sq_sqrt (by positivity)
    have habs : |x| < √(x ^ 2 + a * b) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith)
    have ht : 0 < x + √(x ^ 2 + a * b) := by linarith [neg_abs_le x]
    have ht0 : x + √(x ^ 2 + a * b) ≠ 0 := ht.ne'
    refine ⟨x + √(x ^ 2 + a * b), ht, ?_⟩
    rw [hφ]
    field_simp
    linear_combination hs
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' t) (Ioi 0) t := by
    intro t ht
    have ht : (0 : ℝ) < t := ht
    exact (((hasDerivAt_id' t).sub ((hasDerivAt_inv ht.ne').const_mul (a * b))).div_const
      2).hasDerivWithinAt
  have hmono : StrictMonoOn φ (Ioi 0) := by
    intro t1 h1 t2 h2 hlt
    have h1 : (0 : ℝ) < t1 := h1
    have hd : a * b / t2 < a * b / t1 := div_lt_div_of_pos_left hab h1 hlt
    simp only [hφ, ← div_eq_mul_inv]
    linarith
  have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hmono.injOn
    (F ((a + b) / 2) (√(a * b)))
  rw [himg, Measure.restrict_univ] at hcv
  have heven : ∫ x, F ((a + b) / 2) (√(a * b)) x =
      2 * ∫ x in Ioi (0 : ℝ), F ((a + b) / 2) (√(a * b)) x := by
    rw [← integral_comp_abs (f := F ((a + b) / 2) (√(a * b)))]
    congr 1
    ext x
    simp only [F, sq_abs]
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      |φ' t| • F ((a + b) / 2) (√(a * b)) (φ t) = 2 * F a b t := by
    intro t ht
    have ht : (0 : ℝ) < t := ht
    have ht0 : t ≠ 0 := ht.ne'
    set k := (t ^ 2 + a * b) / (4 * t ^ 2) with hk
    have hkpos : 0 < k := by rw [hk]; positivity
    have hk0 : k ≠ 0 := hkpos.ne'
    have hprod : (φ t ^ 2 + ((a + b) / 2) ^ 2) * (φ t ^ 2 + √(a * b) ^ 2) =
        k ^ 2 * ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)) := by
      rw [hg2, hk, hφ]
      field_simp
      ring
    have hder : φ' t = 2 * k := by
      rw [hφ', hk]
      field_simp
      ring
    have hP : 0 < √((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)) := Real.sqrt_pos.mpr (by positivity)
    have hP0 := hP.ne'
    simp only [F, smul_eq_mul]
    rw [hprod, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hkpos.le, hder,
      abs_of_pos (mul_pos two_pos hkpos)]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul] at hcv
  linarith [heven, hcv]

/-- Gauss's quadratic transformation, at the level of the integrals. -/
lemma integral_agm_step (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ t in (0 : ℝ)..π / 2, (√(b ^ 2 + (a ^ 2 - b ^ 2) * cos t ^ 2))⁻¹ =
      ∫ t in (0 : ℝ)..π / 2,
        (√(√(a * b) ^ 2 + (((a + b) / 2) ^ 2 - √(a * b) ^ 2) * cos t ^ 2))⁻¹ := by
  have hg : 0 < √(a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  rw [tan_subst a b hb, tan_subst _ _ hg, landen a b ha hb]

end OMA390388H1

-- Step mo-390388.R1.H1: hypothesis H1 of reduction mo-390388.R1
-- Credit: @shenxicao
theorem OMA.solution : OMA.R_mo_390388_R1.H1 := by
  unfold OMA.R_mo_390388_R1.H1
  intro J a b hb hab
  simp only [J]
  rw [OMA390388H1.integral_agm_step a b (hb.trans_le hab) hb]
