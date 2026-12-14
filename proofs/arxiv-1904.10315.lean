import OMAStatements.S_arxiv_1904_10315

open OMA.S_arxiv_1904_10315

namespace OMA.P_arxiv_1904_10315

open PowerSeries

theorem sq_S (c : ℂ) :
    (rescale c (binomialSeries ℂ (1 / 2 : ℂ))) ^ 2 = 1 + C c * X := by
  rw [← map_pow, sq, ← binomialSeries_add]
  have h : (1 / 2 + 1 / 2 : ℂ) = ((1 : ℕ) : ℂ) := by norm_num
  rw [h, binomialSeries_nat, pow_one, map_add, map_one, rescale_X]

theorem cc_S (c : ℂ) :
    constantCoeff (rescale c (binomialSeries ℂ (1 / 2 : ℂ))) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
  simp

end OMA.P_arxiv_1904_10315

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_arxiv_1904_10315.main := by
  intro α β hα hβ L
  set S := rescale (4 * (β ^ 2 - 1)) (binomialSeries ℂ (1 / 2 : ℂ)) with hSdef
  have hS : S ^ 2 = 1 - 8 * X := by
    rw [hSdef, OMA.P_arxiv_1904_10315.sq_S, hβ]
    have : C (4 * (-1 - 1) : ℂ) = -8 := by
      rw [show (4 * (-1 - 1) : ℂ) = -8 by norm_num, map_neg]
      rfl
    rw [this]; ring
  have hSc : constantCoeff S = 1 := OMA.P_arxiv_1904_10315.cc_S _
  set a : PowerSeries ℂ := C α with ha_def
  set b : PowerSeries ℂ := C β with hb_def
  have ha : a ^ 2 = 1 := by rw [ha_def, ← map_pow, hα, map_one]
  have hb : b ^ 2 = -1 := by rw [hb_def, ← map_pow, hβ, map_neg, map_one]
  have h4 : C (4 * β) = 4 * b := by
    rw [hb_def, map_mul]
    rfl
  set u : PowerSeries ℂ := 1 - 4 * X with hu_def
  have huc : constantCoeff u ≠ 0 := by
    rw [hu_def]; simp
  unfold rootFormula
  rw [← hSdef, h4, ← hu_def, eq_mul_inv_iff_mul_eq huc]
  constructor
  · rintro ⟨hc, hE⟩
    have key : (L * u - 4 * b * X - a * S) * (L * u - 4 * b * X + a * S) = 0 := by
      linear_combination u * hE + (4 * X * u + 16 * X ^ 2) * hb - S ^ 2 * ha - hS
    rcases mul_eq_zero.mp key with h | h
    · linear_combination h
    · exfalso
      have h2 := congrArg constantCoeff h
      rw [hu_def] at h2
      simp [ha_def, hc, hSc] at h2
      rw [h2] at hα
      norm_num at hα
  · intro h
    rw [← ha_def] at h
    refine ⟨?_, ?_⟩
    · have h2 := congrArg constantCoeff h
      rw [hu_def] at h2
      simpa [ha_def, hSc] using h2
    · have hu0 : u ^ 2 ≠ 0 := by
        apply pow_ne_zero
        intro h0
        rw [h0] at huc
        simp at huc
      apply mul_left_cancel₀ hu0
      linear_combination (L * u + 4 * b * X + a * S) * h - 4 * X * (L*u + 4*b*X + a*S + 2*b*u) * h
        + (1 - 4 * X) * (S ^ 2 * ha + hS - 4 * X * hb)
