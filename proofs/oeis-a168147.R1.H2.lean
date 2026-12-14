import OMAReductions.R_oeis_a168147_R1

open Polynomial

theorem OMA.solution : OMA.R_oeis_a168147_R1.H2 := by
  unfold OMA.R_oeis_a168147_R1.H2
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have hlead : (C (10 : ℚ) * X ^ 3).natDegree = 3 :=
      natDegree_C_mul_X_pow 3 10 (by norm_num)
    have hsmall : (C (1 : ℚ)).natDegree < (C (10 : ℚ) * X ^ 3).natDegree := by
      simp [hlead]
    rw [natDegree_add_eq_left_of_natDegree_lt hsmall, hlead]
    decide
  · intro x hx
    simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hx
    have hc : x ^ 3 = -(1 : ℚ) / 10 := by linarith
    -- A reduced denominator cubed cannot equal 10.
    have hnormalized : (-(1 : ℚ) / 10).den = 10 := by decide +kernel
    have hd : x.den ^ 3 = 10 := by
      simpa only [Rat.den_pow, hnormalized] using congrArg Rat.den hc
    by_cases h : x.den ≤ 2
    · have hpow := Nat.pow_le_pow_left h 3
      rw [hd] at hpow
      norm_num at hpow
    · have hpow := Nat.pow_le_pow_left (show 3 ≤ x.den by omega) 3
      rw [hd] at hpow
      norm_num at hpow
