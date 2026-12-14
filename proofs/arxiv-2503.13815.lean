import OMAStatements.S_arxiv_2503_13815

open OMA.S_arxiv_2503_13815

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_13815.main := by
  intro a τ x y z w v p₂₃ p₂₄ p₂₅ p₂₆ p₃₄ p₃₅ p₃₆ p₄₅ p₄₆ p₅₆ ha haτ hτ hs
  have hsq : (197 : ℝ) / 10 < Real.sqrt 390 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have ha' : (97 : ℝ) / 100 < a := by linarith
  have hc : (9 : ℝ) / 10 ≤ a * τ := by nlinarith
  have hv : v = -(x + y + z + w) := by linarith
  subst hv
  unfold b₁
  have h1 : 0 ≤ 1 - τ := by linarith
  have h2 : 0 ≤ 5 * (a * τ) / 3 - 3 / 2 := by linarith
  have h3 : 0 ≤ a * τ - 1 / 2 := by linarith
  have h4 : 0 ≤ a * τ := by linarith
  have h5 : 0 ≤ 2 * (a * τ) - τ := by linarith
  have h6 : 0 ≤ 2 * (a * τ) - 1 := by linarith
  nlinarith [mul_nonneg h1 (sq_nonneg x), mul_nonneg h2 (sq_nonneg (x + y)),
    mul_nonneg h3 (sq_nonneg (x - y)), mul_nonneg h4 (sq_nonneg (z - w)),
    mul_nonneg h4 (sq_nonneg (z + x + y + z + w)), mul_nonneg h4 (sq_nonneg (w + x + y + z + w)),
    mul_nonneg h5 (sq_nonneg p₂₃), mul_nonneg h5 (sq_nonneg p₂₄),
    mul_nonneg h5 (sq_nonneg p₂₅), mul_nonneg h5 (sq_nonneg p₂₆),
    mul_nonneg h6 (sq_nonneg p₃₄), mul_nonneg h6 (sq_nonneg p₃₅),
    mul_nonneg h6 (sq_nonneg p₃₆), mul_nonneg h4 (sq_nonneg p₄₅),
    mul_nonneg h4 (sq_nonneg p₄₆), mul_nonneg h4 (sq_nonneg p₅₆)]
