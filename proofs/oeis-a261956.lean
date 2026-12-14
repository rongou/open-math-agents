import OMAStatements.S_oeis_a261956

open OMA.S_oeis_a261956 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a261956.main := by
  have s : ∀ k, a (k+6) = a (k+4) + inc (k+6) := fun k => by rw [a]
  have r : ∀ n, 13 < n → a n = a (n-2) + a (n-8) - a (n-10) := fun n hn => by
    obtain ⟨k,rfl⟩ : ∃ k, n = k+14 := ⟨n-14, by omega⟩
    have : a (k+14) = a (k+12) + inc (k+14) := s (k+8)
    have := s k
    have : inc (k+14) = inc (k+6) := by simp only [inc, show (k+14)%8 = (k+6)%8 by omega, show (k+14)%2 = (k+6)%2 by omega]
    simp only [Nat.reduceSubDiff]
    omega
  refine ⟨ext fun n => ?_, r⟩
  rw [show ((X - 1)^2 * (X + 1)^2 * (X^2+1) * (X^4+1) : PowerSeries ℤ) = 1 - X^2 - X^8 + X^10 by ring]
  simp only [← map_ofNat (C (R := ℤ)), coeff_C, mul_add, mul_sub, mul_one, map_add, map_sub, map_neg, coeff_mul_X_pow', coeff_mk, coeff_C_mul, coeff_X, coeff_one]
  by_cases h : n ≤ 13
  · interval_cases n <;> norm_num [a, inc]
  · obtain ⟨k,rfl⟩ : ∃ k, n = k+14 := ⟨n-14, by omega⟩
    have := r (k+14) (by omega)
    simp at this ⊢
    linarith
