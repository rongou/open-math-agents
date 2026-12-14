import OMAStatements.S_mo_264059

open OMA.S_mo_264059

open MeasureTheory Real

-- F = 2 sin(πx/2) cos(πy) and G = cos(πx/2) sin(πy) have the same partial derivative D in x and
-- in y respectively, so both identities give the same integral, but the sign means differ.
theorem OMA.solution : type_of% @OMA.S_mo_264059.main := by
  rintro ⟨μ, hμ, transform⟩
  let F (z : ℝ × ℝ) := 2 * sin (π/2*z.1) * cos (π*z.2)
  let G (z : ℝ × ℝ) := cos (π/2*z.1) * sin (π*z.2)
  let D (z : ℝ × ℝ) := π * cos (π/2*z.1) * cos (π*z.2)
  have hx : dx F = D := funext fun z => by
    convert ((((hasDerivAt_const_mul (x := z.1) (π/2)).sin).const_mul 2).mul_const
      (cos (π*z.2))).deriv using 1 <;> dsimp [dx, F, D] <;> ring
  have hy : dy G = D := funext fun z => by
    convert (((hasDerivAt_const_mul (x := z.2) π).sin).const_mul (cos (π/2*z.1))).deriv using 1 <;>
      dsimp [dy, G, D] <;> ring
  have intD : Integrable D μ := .of_bound (C := π) (by dsimp [D]; fun_prop) (ae_of_all _ fun z => by
    have := mul_le_one₀ (abs_cos_le_one (π/2*z.1)) (abs_nonneg _) (abs_cos_le_one (π*z.2))
    simp only [D, norm_mul, Real.norm_eq_abs, abs_of_pos pi_pos]
    nlinarith [pi_pos])
  have hF := (transform F (by dsimp [F]; fun_prop)).1
  have hG := (transform G (by dsimp [G]; fun_prop)).2
  rw [hx] at hF
  rw [hy] at hG
  have := (hF intD).trans (hG intD).symm
  norm_num [signMean, F, G, sin_neg, cos_neg] at this
