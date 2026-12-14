import OMAStatements.S_oeis_a257388

-- A257388: Mathar's recurrence, proved from the defining convolution recursion.
-- With F the generating function, F - X^2 F^2 = 1/(1-4X), so (1-4X) G^2 = 1 - 4X - 4X^2 for
-- G = 2 X^2 F - 1. Differentiating and eliminating G^2 gives a linear differential equation
-- for F; its coefficient of X^(n+1) is the recurrence.

open PowerSeries OMA.S_oeis_a257388
theorem OMA.solution : type_of% @OMA.S_oeis_a257388.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hW : (mk a : ℤ⟦X⟧) - X ^ 2 * mk a ^ 2 = mk ((4 : ℤ) ^ ·) := by
    ext n
    match n with
    | 0 => simp [a]
    | 1 => simp [a, coeff_X_pow_mul']
    | n + 2 =>
      rw [map_sub, coeff_X_pow_mul, sq, coeff_mul, coeff_mk, coeff_mk, a,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (mk a) * coeff j (mk a)),
        Fin.sum_univ_eq_sum_range (fun k => a k * a (n - k))]
      simp
  have hD : (1 - (X + X) - (X + X)) * (mk ((4 : ℤ) ^ ·) : ℤ⟦X⟧) = 1 := by
    ext n; cases n <;> simp [sub_mul, add_mul, pow_succ] <;> ring
  have hG : (1 - (X + X) - (X + X)) * ((X + X) * X * mk a - 1) ^ 2 = 1 - (X + X) - (X + X) - (X + X) ^ 2 := by
    linear_combination (-4 * X ^ 2 * (1 - 4 * X)) * hW + (-4 * X ^ 2) * hD
  have h := congrArg (d⁄dX ℤ) hG
  simp at h
  have hX : ∀ j, coeff j (X * d⁄dX ℤ (mk a)) = j * a j := fun j => by
    cases j <;> simp [coeff_derivative, mul_comm]
  have E : X * (8 • mk a + 4 • (X * d⁄dX ℤ (mk a)) + X * (X * (112 • mk a + 48 • (X * d⁄dX ℤ (mk a)) + X * (96 • mk a + 64 • (X * d⁄dX ℤ (mk a)))) - 64 • mk a - 32 • (X * d⁄dX ℤ (mk a)))) = 8 • X - 16 • X ^ 2 := by
    simp
    linear_combination ((1 - 4 * X) * (2 * X ^ 2 * mk a - 1)) * h + (4 * (2 * X ^ 2 * mk a - 1) - 2 * (1 - 4 * X) * (4 * X * mk a + 2 * X * (X * d⁄dX ℤ (mk a)))) * hG
  have E2 := congrArg (coeff (m + 4)) E
  simp [hX, coeff_X, -nsmul_eq_mul] at E2
  simp
  push_cast [nsmul_eq_mul] at E2 ⊢
  linarith
