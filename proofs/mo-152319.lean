import OMAStatements.S_mo_152319

open MeasureTheory intervalIntegral

namespace OMA.S_mo_152319

lemma oma_affine_power_integral (r d c k : ℝ) (hr : 1 ≤ r) :
    (∫ t in (0 : ℝ)..d, t ^ r * (c + k * t)) =
      c * (d ^ (r + 1) / (r + 1)) + k * (∫ t in (0 : ℝ)..d, t ^ r * t) := by
  have hc : Continuous (fun t : ℝ => t ^ r) :=
    (Real.contDiff_rpow_const_of_le (n := 1) (by simpa using hr)).continuous
  have h₁ : IntervalIntegrable (fun t : ℝ => c * t ^ r) volume 0 d :=
    (continuous_const.mul hc).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun t : ℝ => k * (t ^ r * t)) volume 0 d :=
    (continuous_const.mul (hc.mul continuous_id)).intervalIntegrable _ _
  calc
    _ = ∫ t in (0 : ℝ)..d, c * t ^ r + k * (t ^ r * t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < r)),
        Real.zero_rpow (by linarith : r + 1 ≠ 0), sub_zero]

lemma oma_affine_power_equation (a b x y : ℝ) (hr : 1 ≤ a + b - 1) (hxy : y < x) :
    (x - y) ^ (a + b - 1) * (b * x + a * y) =
      a / (x - y) * (∫ s in y..x, (s - y) ^ (a + b - 1) * (b * s + a * y)) +
      b / (x - y) * (∫ s in y..x, (x - s) ^ (a + b - 1) * (b * x + a * s)) := by
  let r := a + b - 1
  let d := x - y
  change d ^ r * (b * x + a * y) =
    a / d * (∫ s in y..x, (s - y) ^ r * (b * s + a * y)) +
    b / d * (∫ s in y..x, (x - s) ^ r * (b * x + a * s))
  have h₁ : (∫ s in y..x, (s - y) ^ r * (b * s + a * y)) =
      (∫ t in (0 : ℝ)..d, t ^ r * ((a + b) * y + b * t)) := by
    calc
      _ = ∫ s in y..x, (s - y) ^ r * ((a + b) * y + b * (s - y)) := by
        apply intervalIntegral.integral_congr
        intro s hs
        ring
      _ = _ := by
        simpa only [sub_self, d] using
          (intervalIntegral.integral_comp_sub_right (a := y) (b := x)
            (fun t : ℝ => t ^ r * ((a + b) * y + b * t)) y)
  have h₂ : (∫ s in y..x, (x - s) ^ r * (b * x + a * s)) =
      (∫ t in (0 : ℝ)..d, t ^ r * ((a + b) * x + (-a) * t)) := by
    calc
      _ = ∫ s in y..x, (x - s) ^ r * ((a + b) * x + (-a) * (x - s)) := by
        apply intervalIntegral.integral_congr
        intro s hs
        ring
      _ = _ := by
        simpa only [sub_self, d] using
          (intervalIntegral.integral_comp_sub_left (a := y) (b := x)
            (fun t : ℝ => t ^ r * ((a + b) * x + (-a) * t)) x)
  have hd : 0 < d := sub_pos.mpr hxy
  have hab : a + b ≠ 0 := by linarith
  rw [h₁, h₂, oma_affine_power_integral r d _ _ hr, oma_affine_power_integral r d _ _ hr,
    Real.rpow_add_one hd.ne', show r + 1 = a + b by dsimp [r]; ring]
  field_simp [hd.ne', hab]
  ring

end OMA.S_mo_152319

open OMA.S_mo_152319

theorem OMA.solution : type_of% @OMA.S_mo_152319.main := by
  intro a b ha hb
  let r := a + b - 1
  have hr : 1 ≤ r := by dsimp [r]; linarith
  have hr0 : r ≠ 0 := by linarith
  refine ⟨fun x y => (x - y) ^ r * (b * x + a * y), ?_, ?_, ?_, ?_⟩
  · apply ContDiff.contDiffOn
    have hc : ContDiff ℝ 1 (fun t : ℝ => t ^ r) := by
      simpa using (Real.contDiff_rpow_const_of_le (n := 1) (by simpa using hr))
    exact (hc.comp (show ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1 - p.2) by fun_prop)).mul (by fun_prop)
  · intro x hx hx'
    simp [Real.zero_rpow hr0]
  · intro x y hy hxy hx
    rcases lt_or_eq_of_le hxy with h | h
    · exact oma_affine_power_equation a b x y hr h
    · subst x
      simp [Real.zero_rpow hr0]
  · rintro ⟨C, hC⟩
    have h₁ := hC (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num)
    have h₂ := hC 1 (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    change ((1 : ℝ) / 2 - 0) ^ r * (b * (1 / 2) + a * 0) = C * ((1 : ℝ) / 2 - 0) ^ r at h₁
    change (1 - (1 : ℝ) / 2) ^ r * (b * 1 + a * (1 / 2)) = C * (1 - (1 : ℝ) / 2) ^ r at h₂
    rw [sub_zero, mul_zero, add_zero] at h₁
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_one] at h₂
    have hpow : 0 < ((1 : ℝ) / 2) ^ r := Real.rpow_pos_of_pos (by norm_num) _
    have heq : (((1 : ℝ) / 2) ^ r) * (b * (1 / 2)) = (((1 : ℝ) / 2) ^ r) * (b + a * (1 / 2)) :=
      h₁.trans h₂.symm
    have := mul_left_cancel₀ hpow.ne' heq
    linarith