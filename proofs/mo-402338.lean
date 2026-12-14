import OMAStatements.S_mo_402338

open OMA.S_mo_402338

namespace SparseFeedback

theorem characteristic (gain : ℝ) (z : ℂ) :
    (Matrix.diagonal (fun _ => z) - closedLoop gain).det =
      cubic (1 + gain) (1 + gain) (1 / 2 + (29 / 2) * gain) z := by
  rw [Matrix.det_fin_three]
  norm_num [closedLoop, cubic, Matrix.diagonal_apply, Fin.ext_iff]
  ring

theorem cubic_stable {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hgap : c < a * b)
    {z : ℂ} (hz : cubic a b c z = 0) : z.re < 0 := by
  let x : ℝ := z.re
  let y : ℝ := z.im
  have hreal : x ^ 3 - 3 * x * y ^ 2 + a * (x ^ 2 - y ^ 2) + b * x + c = 0 := by
    have h := congrArg Complex.re hz
    simp [cubic, pow_succ, Complex.mul_re, Complex.mul_im] at h
    dsimp [x, y]
    linear_combination h
  have himag : y * (3 * x ^ 2 - y ^ 2 + 2 * a * x + b) = 0 := by
    have h := congrArg Complex.im hz
    simp [cubic, pow_succ, Complex.mul_re, Complex.mul_im] at h
    dsimp [x, y]
    linear_combination h
  change x < 0
  by_contra! hx
  rcases mul_eq_zero.mp himag with hy | hy
  · rw [hy] at hreal
    have h1 := pow_nonneg hx 3
    have h2 := mul_nonneg ha.le (sq_nonneg x)
    have h3 := mul_nonneg hb.le hx
    nlinarith
  · have hsq : y ^ 2 = 3 * x ^ 2 + 2 * a * x + b := by linarith
    have hbad : 8 * x ^ 3 + 8 * a * x ^ 2 + 2 * (a ^ 2 + b) * x + (a * b - c) = 0 := by
      rw [hsq] at hreal
      linear_combination -hreal
    have h1 := pow_nonneg hx 3
    have h2 := mul_nonneg ha.le (sq_nonneg x)
    have h3 := mul_nonneg (add_nonneg (sq_nonneg a) hb.le) hx
    linarith

theorem stable_zero : Stable 0 := by
  intro z hz
  rw [characteristic] at hz
  have h : cubic 1 1 (1 / 2) z = 0 := by simpa using hz
  exact cubic_stable (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

theorem stable_fifteen : Stable 15 := by
  intro z hz
  rw [characteristic] at hz
  have h : cubic 16 16 218 z = 0 := by
    norm_num at hz
    exact hz
  exact cubic_stable (by norm_num) (by norm_num) (by norm_num) (by norm_num) h

theorem positive_root :
    ∃ z : ℂ, (Matrix.diagonal (fun _ => z) - closedLoop 1).det = 0 ∧ 0 < z.re := by
  let z : ℂ := ⟨1 / 2, Real.sqrt 19 / 2⟩
  have sq : (Real.sqrt 19) ^ 2 = 19 := Real.sq_sqrt (by norm_num)
  refine ⟨z, ?_, by norm_num [z]⟩
  rw [characteristic]
  have hFactor :
      cubic (1 + 1) (1 + 1) (1 / 2 + 29 / 2 * 1) z =
        (z + 3) * (z ^ 2 - z + 5) := by
    unfold cubic
    push_cast
    ring
  rw [hFactor]
  have hQuad : z ^ 2 - z + 5 = 0 := by
    apply Complex.ext
    · simp [z, pow_succ, Complex.mul_re]
      nlinarith [sq]
    · simp [z, pow_succ, Complex.mul_im]
      ring
  simp [hQuad]

theorem unstable_one : ¬ Stable 1 := by
  intro hs
  obtain ⟨z, hz, hpos⟩ := positive_root
  exact (not_lt_of_ge hpos.le) (hs z hz)

theorem stabilization_set_disconnected :
    ¬ IsPreconnected {gain : ℝ | Stable gain} := by
  intro h
  have h0 : (0 : ℝ) ∈ {gain : ℝ | Stable gain} := stable_zero
  have h15 : (15 : ℝ) ∈ {gain : ℝ | Stable gain} := stable_fifteen
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 15 := by norm_num
  exact unstable_one (h.ordConnected.out h0 h15 h1)


end SparseFeedback

open SparseFeedback

theorem OMA.solution : type_of% @OMA.S_mo_402338.main := by
  exact ⟨characteristic, fun _ _ _ ha hb hc hgap _ hz =>
    cubic_stable ha hb hc hgap hz, stable_zero, stable_fifteen,
    positive_root, stabilization_set_disconnected⟩
