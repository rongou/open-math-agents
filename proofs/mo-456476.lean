import OMAStatements.S_mo_456476

theorem OMA.solution : type_of% @OMA.S_mo_456476.main := by
  intro c_0 c_tam sha N_3 L hN_pos h3N hHasse hL ⟨k, hk⟩
  have hsqrt : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hN_lt : (N_3 : ℝ) < 8 := by
    have h1 : (N_3 : ℝ) - 4 ≤ 2 * Real.sqrt 3 := (abs_le.mp hHasse).2
    linarith
  have hN_lt_nat : N_3 < 8 := by
    exact_mod_cast hN_lt
  have hN_cases : N_3 = 3 ∨ N_3 = 6 := by
    omega
  subst hL
  have hq : ((c_0 * sha * c_tam * N_3 : ℕ) : ℚ) = (9 * k : ℤ) := by
    have h1 : (c_0 : ℚ) * (((sha * c_tam : ℕ) : ℚ) / 9) * (N_3 : ℚ) = (k : ℚ) := hk
    have h2 : (c_0 : ℚ) * ((sha * c_tam : ℕ) : ℚ) * (N_3 : ℚ) = 9 * (k : ℚ) := by
      linarith
    push_cast at h2 ⊢
    linarith
  have hz : ((c_0 * sha * c_tam * N_3 : ℕ) : ℤ) = 9 * k := by
    exact_mod_cast hq
  have hdvd9 : 9 ∣ c_0 * sha * c_tam * N_3 := by
    have hk_nonneg : 0 ≤ k := by
      have : (0 : ℤ) ≤ 9 * k := by
        rw [← hz]
        exact Nat.cast_nonneg _
      omega
    refine ⟨k.toNat, ?_⟩
    zify
    rw [Int.toNat_of_nonneg hk_nonneg]
    exact hz
  have hdvd3 : 3 ∣ c_0 * sha * c_tam := by
    rcases hN_cases with rfl | rfl <;> omega
  have hprime3 : Nat.Prime 3 := by decide
  rcases hprime3.dvd_mul.mp hdvd3 with h1 | h3
  · rcases hprime3.dvd_mul.mp h1 with h0 | h2
    · exact Or.inl h0
    · exact Or.inr (Or.inr h2)
  · exact Or.inr (Or.inl h3)
