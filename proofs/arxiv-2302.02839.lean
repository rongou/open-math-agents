import OMAStatements.S_arxiv_2302_02839
open OMA.S_arxiv_2302_02839

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_02839.main := by
  intro σ α hσ _ hD y
  have hσpos : 0 < σ := by linarith
  set s := adjustedSD σ α with hs
  have hspos : 0 < s := by
    rw [hs, adjustedSD]
    exact div_pos hσpos (Real.sqrt_pos.2 hD)
  have hvariance : s ^ 2 = σ ^ 2 / (α + (1 - α) * σ ^ 2) := by
    rw [hs, adjustedSD, div_pow, Real.sq_sqrt hD.le]
  have hroot : Real.sqrt (2 * Real.pi * s ^ 2) = Real.sqrt (2 * Real.pi) * s := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hspos.le]
  have hcancel : σ ^ α * (1 / σ) ^ α = 1 := by
    rw [← Real.mul_rpow hσpos.le (by positivity)]
    rw [show σ * (1 / σ) = 1 by field_simp, Real.one_rpow]
  have hexp : ((1 / 2 - 1 / (2 * σ ^ 2)) * y ^ 2) * α + -(y ^ 2) / 2 =
      -(y ^ 2) / (2 * s ^ 2) := by
    rw [hvariance]
    field_simp [ne_of_gt hσpos, ne_of_gt hD]
    ring
  unfold densityRatio ProbabilityTheory.gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero, Real.coe_toNNReal (s ^ 2) (sq_nonneg s)]
  rw [hroot, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
  calc
    _ = (σ ^ α * (1 / σ) ^ α) * ((Real.sqrt (2 * Real.pi) * s)⁻¹ *
        (Real.exp (((1 / 2 - 1 / (2 * σ ^ 2)) * y ^ 2) * α) *
          Real.exp (-(y ^ 2) / 2))) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by rw [hcancel, one_mul, ← Real.exp_add, hexp]
