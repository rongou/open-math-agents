import OMAStatements.S_arxiv_2209_05389

open OMA.S_arxiv_2209_05389

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_05389.main := by
  intro N s q lam A B C D hN hs hs1 hq1 hq2 hA hB hC hD h1 h2
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hq : 2 < q := by
    have : 0 < 4 * s / N := by positivity
    linarith
  have hqpos : 0 < q := by linarith
  have hqne : q ≠ 0 := hqpos.ne'
  have hden : 0 < 2 * (N : ℝ) - (N - 2 * s) * q := by linarith
  have hnum : 0 < (q - 2) * N - 4 * s := by
    have h := hq1
    rw [show 2 + 4 * s / N = (2 * N + 4 * s) / N by field_simp] at h
    rw [div_lt_iff₀ hNpos] at h
    linarith
  have h2' : q * ((N - 2 * s) * A + (N + 2) * B) = q * N * lam * C + 2 * N * D := by
    rw [h2]; field_simp
  have c1' : 2 * q * (s * A) = 2 * q * B + (q - 2) * N * D := by
    linear_combination q * N * h1 - h2'
  have c1 : s * A = B + (q - 2) / (2 * q) * N * D := by
    have : 2 * q * (s * A) = 2 * q * (B + (q - 2) / (2 * q) * N * D) := by
      rw [show 2 * q * (B + (q - 2) / (2 * q) * N * D) = 2 * q * B + (q - 2) * N * D by
        field_simp]
      exact c1'
    have h2q : (2 * q) ≠ 0 := by positivity
    exact mul_left_cancel₀ h2q this
  have c2 : 2 * (1 + s) * B - 2 * s * lam * C = (2 * N / q - (N - 2 * s)) * D := by
    have : q * (2 * (1 + s) * B - 2 * s * lam * C) = q * ((2 * N / q - (N - 2 * s)) * D) := by
      rw [show q * ((2 * N / q - (N - 2 * s)) * D) = 2 * N * D - q * (N - 2 * s) * D by
        field_simp]
      linear_combination -c1' + 2 * q * s * h1
    exact mul_left_cancel₀ hqne this
  have hdne : 2 * (N : ℝ) - (N - 2 * s) * q ≠ 0 := hden.ne'
  have hk : 0 < kexp N s q := by unfold kexp; positivity
  have hk1 : 1 + kexp N s q = 2 * s * (q - 2) / (2 * N - (N - 2 * s) * q) := by
    unfold kexp
    rw [eq_div_iff hdne, add_mul, div_mul_cancel₀ _ hdne]
    ring
  have hD : D = q * (2 * (1 + s) * B - 2 * s * lam * C) / (2 * N - (N - 2 * s) * q) := by
    rw [eq_div_iff hdne, c2]
    field_simp
  have c4 : Φ lam q A B C D = (1 + s) / (2 * s) * (1 + kexp N s q) * B
      - (1 + kexp N s q) * lam / 2 * C := by
    unfold Φ
    rw [show A + B - lam * C = D by linarith, hk1, hD]
    field_simp
  refine ⟨c1, c2, hk, c4, ?_⟩
  rw [c4]
  have : 0 ≤ (1 + s) / (2 * s) * (1 + kexp N s q) * B := by positivity
  linarith
