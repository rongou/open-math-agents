import OMAStatements.S_mo_135887

-- Problem: Approximation by binary fractions (MathOverflow 135887)
-- Credit: @yhay81
-- x = 1/3, c = 1/4: |1/3 - p/2^k| = |2^k - 3p| / (3 * 2^k) and 3 does not divide 2^k.

namespace OMA.P135887

theorem three_ndvd (p : ℤ) (k : ℕ) : 2 ^ k - 3 * p ≠ 0 := by
  intro h
  have h3 : ((3 : ℕ) : ℤ) ∣ ((2 ^ k : ℕ) : ℤ) := ⟨p, by push_cast; linarith⟩
  rw [Int.natCast_dvd_natCast] at h3
  have := Nat.prime_three.dvd_of_dvd_pow h3
  omega

theorem sol : ∃ x c : ℝ, 0 < c ∧ ∀ (p : ℤ) k, c / 2 ^ k < |x - p / 2 ^ k| := by
  refine ⟨1 / 3, 1 / 4, by norm_num, fun p k => ?_⟩
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have h1 : (1 : ℝ) ≤ |(2 : ℝ) ^ k - 3 * p| := by
    have : (1 : ℤ) ≤ |2 ^ k - 3 * p| := Int.one_le_abs (three_ndvd p k)
    have h2 : ((|2 ^ k - 3 * p| : ℤ) : ℝ) = |(2 : ℝ) ^ k - 3 * p| := by push_cast; rfl
    rw [← h2]; exact_mod_cast this
  rw [show (1 / 3 : ℝ) - p / 2 ^ k = (2 ^ k - 3 * p) / (3 * 2 ^ k) by field_simp,
    abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * 2 ^ k), div_lt_div_iff₀ hk (by positivity)]
  nlinarith

end OMA.P135887

theorem OMA.solution : type_of% @OMA.S_mo_135887.main := OMA.P135887.sol
