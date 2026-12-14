import OMAStatements.S_mo_83728

open OMA.S_mo_83728

theorem OMA.solution : type_of% @OMA.S_mo_83728.main := by
  intro R K _ _ _ _ _ _ _ I₁ I₂ I₃ s₁ s₂ s₃
  have key : (((s₁ : ℤ) : ℚ) * FractionalIdeal.absNorm I₁) *
      (((s₂ : ℤ) : ℚ) * FractionalIdeal.absNorm I₂) *
      (((s₃ : ℤ) : ℚ) * FractionalIdeal.absNorm I₃) =
      (((s₁ * s₂ * s₃ : ℤˣ) : ℤ) : ℚ) * FractionalIdeal.absNorm (I₁ * I₂ * I₃) := by
    simp only [map_mul, Units.val_mul, Int.cast_mul]
    ring
  rw [key]
  constructor
  · rintro ⟨hle, h⟩
    obtain ⟨J, hJ⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle
    rw [← hJ, FractionalIdeal.coeIdeal_absNorm] at h
    rcases Int.units_eq_one_or (s₁ * s₂ * s₃) with hs | hs
    · rw [hs] at h
      simp only [Units.val_one, Int.cast_one, one_mul] at h
      have hJ1 : Ideal.absNorm J = 1 := by exact_mod_cast h
      have htop := Ideal.absNorm_eq_one_iff.mp hJ1
      refine ⟨?_, hs⟩
      rw [← hJ, htop, FractionalIdeal.coeIdeal_top]
    · rw [hs] at h
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h
      have : (0 : ℚ) ≤ (Ideal.absNorm J : ℚ) := Nat.cast_nonneg _
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨h1.le, ?_⟩
    rw [h1, h2, FractionalIdeal.absNorm_one]
    simp
