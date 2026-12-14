import OMAStatements.S_mo_40623

theorem OMA.solution : type_of% @OMA.S_mo_40623.main := by
  constructor
  · intro a b α w ha hα hw hwne x hx
    have hα3 : α + 3 ≠ 0 := by intro h; apply hα; linarith
    have hxne : x ≠ 0 := ne_of_gt hx
    have htpos : 0 < x ^ (α + 3) := Real.rpow_pos_of_pos hx (α + 3)
    have h1 : HasDerivAt (fun x : ℝ => 1 / (a * x)) (-a / (a * x) ^ 2) x := by
      have hax : HasDerivAt (fun x : ℝ => a * x) a x := by
        simpa using (hasDerivAt_id x).const_mul a
      refine ((hasDerivAt_const x (1 : ℝ)).div hax (mul_ne_zero ha hxne)).congr_deriv ?_
      ring
    have hpow : HasDerivAt (fun x : ℝ => x ^ (α + 3)) ((α + 3) * x ^ (α + 3 - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hxne)
    have hcomp : HasDerivAt (fun x : ℝ => w (x ^ (α + 3)))
        (((a / (α + 3)) * (x ^ (α + 3)) ^ (-(α + 4) / (α + 3)) -
          (b / (α + 3)) * (w (x ^ (α + 3))) ^ 2) * ((α + 3) * x ^ (α + 3 - 1))) x :=
      (hw (x ^ (α + 3)) htpos).comp x hpow
    have hx2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hprod : HasDerivAt (fun x : ℝ => x ^ 2 * w (x ^ (α + 3)))
        (2 * x * w (x ^ (α + 3)) +
          x ^ 2 * (((a / (α + 3)) * (x ^ (α + 3)) ^ (-(α + 4) / (α + 3)) -
            (b / (α + 3)) * (w (x ^ (α + 3))) ^ 2) * ((α + 3) * x ^ (α + 3 - 1)))) x :=
      hx2.mul hcomp
    have hdenne : x ^ 2 * w (x ^ (α + 3)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hxne) (hwne x hx)
    have h2 : HasDerivAt (fun x : ℝ => 1 / (x ^ 2 * w (x ^ (α + 3))))
        (-(2 * x * w (x ^ (α + 3)) +
          x ^ 2 * (((a / (α + 3)) * (x ^ (α + 3)) ^ (-(α + 4) / (α + 3)) -
            (b / (α + 3)) * (w (x ^ (α + 3))) ^ 2) * ((α + 3) * x ^ (α + 3 - 1)))) /
          (x ^ 2 * w (x ^ (α + 3))) ^ 2) x := by
      refine ((hasDerivAt_const x (1 : ℝ)).div hprod hdenne).congr_deriv ?_
      ring
    have hsum := h1.add h2
    refine hsum.congr_deriv ?_
    have hrpow1 : (x ^ (α + 3)) ^ (-(α + 4) / (α + 3)) = x ^ (-(α + 4)) := by
      rw [← Real.rpow_mul (le_of_lt hx)]
      congr 1
      field_simp [hα3]
    have hrpow2 : x ^ (-(α + 4)) * x ^ (α + 3 - 1) = x ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hx]
      congr 1
      ring
    have hrpow3 : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (le_of_lt hx),
        Real.rpow_natCast]
    have hrpow4 : x ^ 2 * x ^ (α + 3 - 1) = x ^ 4 * x ^ α := by
      have h2r : x ^ 2 = x ^ (2 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
      have h4r : x ^ 4 = x ^ (4 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
      rw [h2r, h4r, ← Real.rpow_add hx, ← Real.rpow_add hx]
      congr 1
      ring
    rw [hrpow1]
    have hw_ne : w (x ^ (α + 3)) ≠ 0 := hwne x hx
    have hsimpl : x ^ 2 * (((a / (α + 3)) * x ^ (-(α + 4)) -
        (b / (α + 3)) * (w (x ^ (α + 3))) ^ 2) * ((α + 3) * x ^ (α + 3 - 1))) =
        a - b * x ^ 4 * x ^ α * (w (x ^ (α + 3))) ^ 2 := by
      have hsub : ((a / (α + 3)) * x ^ (-(α + 4)) -
          (b / (α + 3)) * (w (x ^ (α + 3))) ^ 2) * ((α + 3) * x ^ (α + 3 - 1)) =
          a * (x ^ (-(α + 4)) * x ^ (α + 3 - 1)) -
          b * (w (x ^ (α + 3))) ^ 2 * x ^ (α + 3 - 1) := by
        field_simp [hα3]
      rw [hsub, hrpow2, hrpow3, mul_sub]
      have h1' : x ^ 2 * (a * (x ^ 2)⁻¹) = a := by
        field_simp [hxne]
      have h2' : x ^ 2 * (b * (w (x ^ (α + 3))) ^ 2 * x ^ (α + 3 - 1)) =
          b * x ^ 4 * x ^ α * (w (x ^ (α + 3))) ^ 2 := by
        calc x ^ 2 * (b * (w (x ^ (α + 3))) ^ 2 * x ^ (α + 3 - 1))
            = b * (x ^ 2 * x ^ (α + 3 - 1)) * (w (x ^ (α + 3))) ^ 2 := by ring
          _ = b * (x ^ 4 * x ^ α) * (w (x ^ (α + 3))) ^ 2 := by rw [hrpow4]
          _ = b * x ^ 4 * x ^ α * (w (x ^ (α + 3))) ^ 2 := by ring
      rw [h1', h2']
    rw [hsimpl]
    field_simp [ha, hxne, hw_ne]
    ring
  · intro n
    have h1 : (2 * (n : ℝ) - 1) ≠ 0 := by
      intro h
      have h2 : (2 * n - 1 : ℤ) = 0 := by exact_mod_cast h
      omega
    have h2 : (2 * (n : ℝ) - 3) ≠ 0 := by
      intro h
      have h3 : (2 * n - 3 : ℤ) = 0 := by exact_mod_cast h
      omega
    have h3 : (2 * ((n - 1 : ℤ) : ℝ) - 1) = 2 * (n : ℝ) - 3 := by
      push_cast; ring
    constructor
    · intro h
      have h' : -(4 * (n : ℝ)) = -3 * (2 * (n : ℝ) - 1) := (div_eq_iff h1).mp h
      exact h2 (by linarith)
    · rw [h3]
      push_cast
      have hα3 : -(4 * (n : ℝ)) / (2 * (n : ℝ) - 1) + 3 = (2 * (n : ℝ) - 3) / (2 * (n : ℝ) - 1) := by
        rw [div_add' _ _ _ h1]
        congr 1; ring
      have hα4 : -(4 * (n : ℝ)) / (2 * (n : ℝ) - 1) + 4 = (4 * (n : ℝ) - 4) / (2 * (n : ℝ) - 1) := by
        rw [div_add' _ _ _ h1]
        congr 1; ring
      rw [hα3, hα4, neg_div, div_div_div_cancel_right₀ h1]
      congr 1; ring
