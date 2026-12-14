import OMAReductions.R_OeisA34693_exists_k_stronger_R2

theorem OMA.solution : OMA.R_OeisA34693_exists_k_stronger_R2.H1 := by
  intro h n hn
  obtain ⟨k, hk_lt, hprime⟩ := h n hn
  refine ⟨k, ?_, hprime⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hroot_eq : Real.nthRoot 4 (n : ℝ) = (n : ℝ) ^ (((4 : ℕ) : ℝ)⁻¹) :=
    Real.nthRoot_of_even (by decide) (n : ℝ)
  have hroot_pos : 0 < Real.nthRoot 4 (n : ℝ) := by
    rw [hroot_eq]
    exact Real.rpow_pos_of_pos hn_pos _
  have hroot_pow : (Real.nthRoot 4 (n : ℝ)) ^ 4 = (n : ℝ) := by
    rw [hroot_eq, ← Real.rpow_natCast ((n : ℝ) ^ (((4 : ℕ) : ℝ)⁻¹)) 4, ← Real.rpow_mul hn_pos.le]
    norm_num
  by_cases hk1 : k ≤ 1
  · have hk1' : (k : ℝ) ≤ 1 := by exact_mod_cast hk1
    have hcube : 0 < (Real.nthRoot 4 (n : ℝ)) ^ 3 := pow_pos hroot_pos 3
    linarith
  · have hk_ge : 1 ≤ k := by omega
    have hlt_real : ((k : ℝ) - 1) ^ 4 < ((Real.nthRoot 4 (n : ℝ)) ^ 3) ^ 4 := by
      have h1 : (((k - 1 : ℕ) : ℝ)) ^ 4 < (n : ℝ) ^ 3 := by exact_mod_cast hk_lt
      rw [Nat.cast_sub hk_ge, Nat.cast_one] at h1
      have h2 : ((Real.nthRoot 4 (n : ℝ)) ^ 3) ^ 4 = (n : ℝ) ^ 3 := by
        rw [← pow_mul, mul_comm 3 4, pow_mul, hroot_pow]
      rw [h2]
      exact h1
    have hsub_lt : (k : ℝ) - 1 < (Real.nthRoot 4 (n : ℝ)) ^ 3 := by
      by_contra hle
      push Not at hle
      have hnonneg : 0 ≤ (Real.nthRoot 4 (n : ℝ)) ^ 3 := pow_nonneg hroot_pos.le 3
      have hpow_le : ((Real.nthRoot 4 (n : ℝ)) ^ 3) ^ 4 ≤ ((k : ℝ) - 1) ^ 4 :=
        pow_le_pow_left₀ hnonneg hle 4
      linarith
    linarith
