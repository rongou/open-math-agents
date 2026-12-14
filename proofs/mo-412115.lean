import OMAStatements.S_mo_412115
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_412115.main := by
  intro X _ μ R α A B w z p q G f D hR hA hB hα hpt hsupp i1 i2 i3 i4
  have hM1 : (1 : ℝ) ≤ max 1 (A ^ 2 + B) := le_max_left _ _
  have hM2 : A ^ 2 + B ≤ max 1 (A ^ 2 + B) := le_max_right _ _
  have hR2 : 0 < R ^ 2 := by positivity
  have hαR : R ^ 2 ≤ α := by nlinarith
  have hα0 : 0 < α := by linarith
  -- key pointwise fact
  have hfw : ∀ x, ‖f x‖ ^ 2 ≤ w x ^ 2 * ‖f x‖ ^ 2 := by
    intro x
    by_cases hf : f x = 0
    · simp [hf]
    · have h1 := hsupp x hf
      have : 1 ≤ w x ^ 2 := by nlinarith
      nlinarith [sq_nonneg ‖f x‖]
  -- first integral
  have b1 : |∫ x, (z x * q x + p x ^ 2) * ‖f x‖ ^ 2 ∂μ| ≤
      ∫ x, (A ^ 2 + B) * (w x ^ 2 * ‖f x‖ ^ 2) ∂μ := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (i1.const_mul _) (Filter.Eventually.of_forall ?_)
    intro x
    obtain ⟨hz, hp, hq, -⟩ := hpt x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖f x‖ ^ 2)]
    by_cases hf : f x = 0
    · simp [hf]
    · have h1 := hsupp x hf
      have hp2 : p x ^ 2 ≤ A ^ 2 := by
        rw [← sq_abs (p x)]; exact pow_le_pow_left₀ (abs_nonneg _) hp 2
      have hzq : |z x * q x + p x ^ 2| ≤ w x * B + A ^ 2 := by
        calc |z x * q x + p x ^ 2| ≤ |z x * q x| + |p x ^ 2| := abs_add_le _ _
          _ = |z x| * |q x| + p x ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg (p x))]
          _ ≤ w x * B + A ^ 2 := by
            have := abs_nonneg (q x)
            nlinarith [abs_nonneg (z x)]
      have hw1 : w x ≤ w x ^ 2 := by nlinarith
      have hw2 : 1 ≤ w x ^ 2 := by nlinarith
      have hc : w x * B + A ^ 2 ≤ (A ^ 2 + B) * w x ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hw1 hB, mul_le_mul_of_nonneg_left hw2 (sq_nonneg A)]
      have hfn : 0 ≤ ‖f x‖ ^ 2 := by positivity
      calc |z x * q x + p x ^ 2| * ‖f x‖ ^ 2 ≤ (w x * B + A ^ 2) * ‖f x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hzq hfn
        _ ≤ ((A ^ 2 + B) * w x ^ 2) * ‖f x‖ ^ 2 := mul_le_mul_of_nonneg_right hc hfn
        _ = (A ^ 2 + B) * (w x ^ 2 * ‖f x‖ ^ 2) := by ring
  -- second integral
  have b2 : ‖∫ x, (p x : ℂ) * star (f x) * D x ∂μ‖ ≤
      ∫ x, (R / 2 * A ^ 2 * (w x ^ 2 * ‖f x‖ ^ 2) + 1 / (2 * R) * G x ^ 2) ∂μ := by
    refine norm_integral_le_of_norm_le ((i1.const_mul _).add (i2.const_mul _))
      (Filter.Eventually.of_forall ?_)
    intro x
    obtain ⟨-, hp, -, hD⟩ := hpt x
    rw [norm_mul, norm_mul, Complex.norm_real, norm_star, Real.norm_eq_abs]
    have hfn := norm_nonneg (f x)
    have hDn := norm_nonneg (D x)
    have s1 : |p x| * ‖f x‖ * ‖D x‖ ≤ A * ‖f x‖ * G x := by
      have := abs_nonneg (p x)
      have : |p x| * ‖f x‖ ≤ A * ‖f x‖ := mul_le_mul_of_nonneg_right hp hfn
      calc |p x| * ‖f x‖ * ‖D x‖ ≤ A * ‖f x‖ * ‖D x‖ := mul_le_mul_of_nonneg_right this hDn
        _ ≤ A * ‖f x‖ * G x := mul_le_mul_of_nonneg_left hD (by positivity)
    have s2 : A * ‖f x‖ * G x ≤ R / 2 * A ^ 2 * ‖f x‖ ^ 2 + 1 / (2 * R) * G x ^ 2 := by
      have key : 2 * R * (A * ‖f x‖ * G x) ≤ R ^ 2 * A ^ 2 * ‖f x‖ ^ 2 + G x ^ 2 := by
        nlinarith [sq_nonneg (R * A * ‖f x‖ - G x)]
      have : R / 2 * A ^ 2 * ‖f x‖ ^ 2 + 1 / (2 * R) * G x ^ 2 =
          (R ^ 2 * A ^ 2 * ‖f x‖ ^ 2 + G x ^ 2) / (2 * R) := by field_simp
      rw [this, le_div_iff₀ (by positivity)]
      linarith
    have s3 : R / 2 * A ^ 2 * ‖f x‖ ^ 2 ≤ R / 2 * A ^ 2 * (w x ^ 2 * ‖f x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hfw x) (by positivity)
    linarith
  have I1n : 0 ≤ ∫ x, w x ^ 2 * ‖f x‖ ^ 2 ∂μ := integral_nonneg (fun x => by positivity)
  rw [integral_const_mul] at b1
  rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul] at b2
  set I1 := ∫ x, w x ^ 2 * ‖f x‖ ^ 2 ∂μ
  set I2 := ∫ x, G x ^ 2 ∂μ
  set J1 := ∫ x, (z x * q x + p x ^ 2) * ‖f x‖ ^ 2 ∂μ
  set J2 := ∫ x, (p x : ℂ) * star (f x) * D x ∂μ
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * α), norm_smul, norm_mul, Complex.norm_I,
    one_mul, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < 8 * α / R)]
  -- coefficient bound
  have hq1 : max 1 (A ^ 2 + B) ≤ α / R ^ 2 := by rw [le_div_iff₀ hR2]; linarith
  have hcoef : 6 * A ^ 2 + 2 * B ≤ 8 * α ^ 2 / R ^ 4 := by
    have : α ^ 2 / R ^ 4 = (α / R ^ 2) ^ 2 := by ring
    rw [mul_div_assoc, this]
    nlinarith [sq_nonneg A]
  have t1 : 2 * α * |J1| ≤ 2 * α * ((A ^ 2 + B) * I1) :=
    mul_le_mul_of_nonneg_left b1 (by positivity)
  have t2 : 8 * α / R * ‖J2‖ ≤ 8 * α / R * (R / 2 * A ^ 2 * I1 + 1 / (2 * R) * I2) :=
    mul_le_mul_of_nonneg_left b2 (by positivity)
  have t3 : 8 * α / R * (R / 2 * A ^ 2 * I1 + 1 / (2 * R) * I2) =
      4 * α * A ^ 2 * I1 + 4 * α / R ^ 2 * I2 := by field_simp; ring
  have t4 : (16 * α ^ 3 / R ^ 4 * I1 + 8 * α / R ^ 2 * I2) / 2 =
      α * (8 * α ^ 2 / R ^ 4) * I1 + 4 * α / R ^ 2 * I2 := by field_simp; ring
  rw [t4]
  have t5 : α * (6 * A ^ 2 + 2 * B) * I1 ≤ α * (8 * α ^ 2 / R ^ 4) * I1 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef hα0.le) I1n
  nlinarith

