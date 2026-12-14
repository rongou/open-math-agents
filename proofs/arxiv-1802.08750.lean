import OMAStatements.S_arxiv_1802_08750

open OMA.S_arxiv_1802_08750

theorem OMA.solution : type_of% @OMA.S_arxiv_1802_08750.main := by
  intro A B c₀ hA hAB hB hc
  have hk : 0 < 1 / c₀ := by positivity
  have hkc : 1 / c₀ * c₀ = 1 := by field_simp
  apply Real.sSup_le _ (by positivity)
  rintro r ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  simp only [spectralRatio]
  set t := |y| with ht
  have htpos : 0 < t := lt_of_lt_of_le hc hy
  have hy2 : y ^ 2 = t ^ 2 := (sq_abs y).symm
  have hs : Real.sqrt (x ^ 2 + y ^ 2) ≤ x + t := by
    rw [Real.sqrt_le_left (by linarith), hy2]
    nlinarith [mul_nonneg hx htpos.le]
  have hden : 0 < (1 + B * x) * t := by positivity
  rw [div_le_iff₀ hden]
  have h1 : 1 ≤ 1 / c₀ * t := by nlinarith
  have h2 : B * x ≤ 1 / c₀ * t * (B * x) := by nlinarith [mul_nonneg hB.le hx]
  have h3 : A * x ≤ B * x := mul_le_mul_of_nonneg_right hAB hx
  have h4 : 0 ≤ A * (B * x) * t := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hs hA]
