import OMAStatements.S_mo_385807

theorem OMA.solution : type_of% @OMA.S_mo_385807.main := by
  intro H V _ _ _ _ C hC adag a f
  let f1 : H := ((2 : ℂ)⁻¹) • (f + C f)
  let f2 : H := ((2 * Complex.I : ℂ)⁻¹) • (f - C f)
  have hf1_real : C f1 = f1 := by
    simp [f1, map_smulₛₗ, map_add, hC, add_comm, map_ofNat]
  have hf2_real : C f2 = f2 := by
    have hconj : (starRingEnd ℂ) (2 * Complex.I : ℂ)⁻¹ = -((2 * Complex.I : ℂ)⁻¹) := by
      simp [Complex.conj_I, map_ofNat]
    simp [f2, map_smulₛₗ, map_sub, hC, hconj, neg_smul, smul_sub, map_ofNat, add_comm]
  have hf_eq : f = f1 + Complex.I • f2 := by
    have hI : Complex.I * (2 * Complex.I : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      field_simp [Complex.I_ne_zero]
    calc
      f = ((2 : ℂ)⁻¹) • (f + C f) + ((2 : ℂ)⁻¹) • (f - C f) := by
            rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ f, smul_smul]
            norm_num
      _ = f1 + (Complex.I * (2 * Complex.I : ℂ)⁻¹) • (f - C f) := by
            rw [hI]
      _ = f1 + Complex.I • f2 := by
            rw [mul_smul]
  have hCf_eq : C f = f1 - Complex.I • f2 := by
    calc
      C f = C (f1 + Complex.I • f2) := by rw [← hf_eq]
      _ = C f1 + (starRingEnd ℂ Complex.I) • C f2 := by simp [map_add, map_smulₛₗ]
      _ = f1 - Complex.I • f2 := by simp [hf1_real, hf2_real, Complex.conj_I, sub_eq_add_neg]
  have hphi :
      ((Real.sqrt 2 : ℂ)⁻¹) • (adag f1 + a f1) +
        Complex.I • (((Real.sqrt 2 : ℂ)⁻¹) • (adag f2 + a f2)) =
        ((Real.sqrt 2 : ℂ)⁻¹) • (adag f + a (C f)) := by
    have hadag : adag f = adag f1 + Complex.I • adag f2 := by
      conv_lhs => rw [hf_eq]
      simp [map_add, map_smul]
    have ha : a (C f) = a f1 + Complex.I • a f2 := by
      conv_lhs => rw [hCf_eq]
      simp [map_sub, map_smulₛₗ, Complex.conj_I, sub_eq_add_neg]
    rw [hadag, ha, smul_comm Complex.I ((Real.sqrt 2 : ℂ)⁻¹), ← smul_add]
    congr 1
    rw [smul_add]
    abel
  refine ⟨⟨f1, f2⟩, ⟨hf1_real, hf2_real, hf_eq, hphi⟩, ?_⟩
  rintro ⟨g1, g2⟩ ⟨hg1, hg2, hfg, _⟩
  have hCfg : C f = g1 - Complex.I • g2 := by
    calc
      C f = C (g1 + Complex.I • g2) := by rw [← hfg]
      _ = C g1 + (starRingEnd ℂ Complex.I) • C g2 := by simp [map_add, map_smulₛₗ]
      _ = g1 - Complex.I • g2 := by simp [hg1, hg2, Complex.conj_I, sub_eq_add_neg]
  have hg1_eq : g1 = f1 := by
    have hsum : f + C f = (2 : ℂ) • g1 := by
      rw [hCfg, hfg, two_smul]
      abel
    simp only [f1, hsum, smul_smul]
    norm_num
  have hg2_eq : g2 = f2 := by
    have hdiff : f - C f = (2 * Complex.I : ℂ) • g2 := by
      rw [hCfg, hfg, mul_smul, two_smul]
      abel
    have hinv : (2 * Complex.I : ℂ)⁻¹ * (2 * Complex.I : ℂ) = 1 := by
      field_simp [Complex.I_ne_zero]
    simp only [f2, hdiff, smul_smul, hinv, one_smul]
  exact Prod.ext hg1_eq hg2_eq
