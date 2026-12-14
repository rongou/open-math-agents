import OMAStatements.S_arxiv_2609_38874

open OMA.S_arxiv_2609_38874

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_38874.main := by
  intro p q X B s r hp hq hX hX1 hB hs hsr _
  have hs1 : 0 < s + 1 := by linarith
  have hY : 0 < 1 - (s + 1) * X := by rw [lt_div_iff₀ hs1] at hX1; linarith
  have hr : 0 < r := by linarith
  have hB1 : 0 < 1 + B := by linarith
  set Y := 1 - (s + 1) * X
  set K := r * (1 + B) * X / Y
  set a := r * p - r * B * q / (1 + B) - r * X / Y - r
  set b := -(r * s * X / Y)
  set J : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; 1, -1]
  have hTr : J.trace = -(1 / ((1 + B) * Y)) *
      (B * q * r * Y + r * (1 + B) * ((1 / r + 1 - p) * Y + X)) := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, J, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, a]
    field_simp [hY.ne', hB1.ne', hr.ne']; ring
  have hDet : J.det = r / ((1 + B) * Y) * (B * q * Y + (B + 1) * (1 - p * Y)) := by
    simp only [Matrix.det_fin_two, J, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      a, b]
    field_simp [hY.ne', hB1.ne']
    dsimp [Y]; ring
  refine ⟨?_, J, ?_, hTr, hDet, ?_⟩
  · ext i; fin_cases i
    · simp only [field, Matrix.cons_val_zero, Matrix.cons_val_one, Real.one_rpow, mul_one,
        Pi.zero_apply, Fin.zero_eta]
      rw [show 1 - (s + 1) * X = Y from rfl]
      field_simp [hX.ne', hY.ne', hB1.ne']; dsimp [Y]; ring
    · simp [field]
  · set e0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    set e1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
    have h0 : HasFDerivAt (fun v : Fin 2 → ℝ => v 0) e0 ![1, 1] := hasFDerivAt_apply 0 _
    have h1 : HasFDerivAt (fun v : Fin 2 → ℝ => v 1) e1 ![1, 1] := hasFDerivAt_apply 1 _
    have hgp : HasDerivAt (fun u : ℝ => K * u ^ p) (K * p) 1 := by
      simpa [Real.one_rpow] using
        (Real.hasDerivAt_rpow_const (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0)) (p := p)).const_mul K
    have hgq : HasDerivAt (fun u : ℝ => 1 + B * u ^ q) (B * q) 1 := by
      simpa [Real.one_rpow] using
        ((Real.hasDerivAt_rpow_const (Or.inl (one_ne_zero : (1 : ℝ) ≠ 0)) (p := q)).const_mul B).const_add 1
    have hg :=
      (hgp.div hgq (by simp [Real.one_rpow]; exact hB1.ne')).comp_hasFDerivAt (![1, 1] : Fin 2 → ℝ) h0
    have hf0 := (hg.mul ((h0.const_sub (1 / X)).sub (h1.const_mul s))).sub (h0.const_mul r)
    rw [hasFDerivAt_pi']
    intro i
    fin_cases i
    · convert hf0 using 1
      · ext v; simp [field, K, Y]
      · ext v
        simp [e0, e1, J, a, b, K, Real.one_rpow, Matrix.toLin'_apply, dotProduct,
          Fin.sum_univ_two]
        field_simp [hX.ne', hY.ne', hB1.ne']; dsimp [Y]; ring
    · convert h0.sub h1 using 1
      · ext v; simp [field]
      · ext v
        simp [e0, e1, J, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
        ring
  · intro hp1
    have hT : J.trace < 0 := by
      rw [hTr]
      have h1 : 0 < 1 / ((1 + B) * Y) := by positivity
      have h2 : 0 ≤ B * q * r * Y := by positivity
      have h3 : 0 < 1 / r := by positivity
      have h4 : 0 < (1 / r + 1 - p) * Y + X := by nlinarith
      have h5 : 0 < r * (1 + B) * ((1 / r + 1 - p) * Y + X) := mul_pos (mul_pos hr hB1) h4
      nlinarith
    have hD : 0 < J.det := by
      rw [hDet]
      have hYlt : Y < 1 := by dsimp [Y]; nlinarith
      have h1p : 0 < 1 - p * Y := by nlinarith
      have h2 : 0 ≤ B * q * Y := by positivity
      have h3 : 0 < r / ((1 + B) * Y) := by positivity
      nlinarith [mul_pos (by linarith : 0 < B + 1) h1p]
    refine ⟨hT, hD, fun μ hμ => ?_⟩
    have hre := congr_arg Complex.re hμ
    have him := congr_arg Complex.im hμ
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      sq, Complex.zero_re, zero_mul, sub_zero, Complex.sub_im, Complex.add_im, Complex.mul_im,
      Complex.zero_im, add_zero] at hre him
    by_cases hi : μ.im = 0
    · rw [hi] at hre; nlinarith [sq_nonneg μ.re]
    · have : μ.im * (2 * μ.re - J.trace) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left hi]
