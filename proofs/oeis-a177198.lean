import OMAStatements.S_oeis_a177198

/-
OEIS A177198, R. J. Mathar's recurrence for Richard Choulet's sequence.
Credit: @science-prince (shorter proof by completing the square).
Statement and first Lean proof: @jleguina, Left to Solve #22427.
Earlier shortenings: @kanato1ili and @VashaTS. Apache-2.0.
Source: https://github.com/lefttosolve2/open-math-agents/blob/9b9b8533b7ff6fc8462615fda6feebcb7e01fa44/proofs/oeis-a177198.lean
-/

open PowerSeries OMA.S_oeis_a177198

namespace Mathar177198

noncomputable def A : ℤ⟦X⟧ := mk a
noncomputable def F : ℤ⟦X⟧ := 1 + (A ^ 2 + C 6) * X - A

-- The convolution leaves just the linear sequence 0, 1, 2, ... after the constant.
lemma tail (n : ℕ) : coeff (n + 1) F = n := by
  rw [F, map_sub, map_add, coeff_one, if_neg (Nat.succ_ne_zero _), coeff_succ_mul_X,
    map_add, coeff_C, sq, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i A * coeff j A)]
  simp only [A, coeff_mk]
  cases n with
  | zero => norm_num [a]
  | succ n =>
    rw [a, Fin.sum_univ_eq_sum_range (fun p => a p * a (n + 1 - p) - 1) (n + 2)]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.succ_ne_zero, if_false]
    push_cast
    ring

noncomputable def B : ℤ⟦X⟧ := (1 - X) * (1 - 2 * X * A)
noncomputable def P : ℤ⟦X⟧ := 1 - 6 * X - 15 * X ^ 2 + 48 * X ^ 3 - 24 * X ^ 4

-- Taking the second difference gives (1-X)^2 F = X^2. Complete the square.
lemma square : B ^ 2 = P := by
  have h : coeff 0 F = 0 := by
    rw [F, map_sub, map_add, coeff_zero_mul_X, coeff_one, A, coeff_mk, a]
    norm_num
  have q : F - (F + F - F * X) * X = X * X := by
    ext n
    cases n with
    | zero => rw [map_sub, h, coeff_zero_mul_X, coeff_zero_mul_X, sub_zero]
    | succ n =>
      rw [map_sub, tail, coeff_succ_mul_X, coeff_succ_mul_X, map_sub, map_add, coeff_X]
      cases n with
      | zero => rw [h, coeff_zero_mul_X]; norm_num
      | succ n =>
        rw [tail, coeff_succ_mul_X]
        cases n with
        | zero => rw [h]; norm_num
        | succ n => rw [tail, if_neg (by omega)]; push_cast; ring
  unfold F at q
  rw [map_ofNat] at q
  unfold B P
  linear_combination 4 * X * q

noncomputable def T : ℤ⟦X⟧ := d⁄dX ℤ A * X

lemma coeff_T (n : ℕ) : coeff n T = n * a n := by
  cases n with
  | zero => simp [T]
  | succ n =>
    rw [T, coeff_succ_mul_X, coeff_derivative, A, coeff_mk, Nat.cast_succ, mul_comm]

lemma d_nat (n : ℕ) [n.AtLeastTwo] : d⁄dX ℤ (no_index (OfNat.ofNat n : ℤ⟦X⟧)) = 0 :=
  Derivation.map_natCast _ n

-- Differentiate the square identity without dividing by B. Horner form makes
-- every shift a single use of coeff_succ_mul_X, including the boundary n = 5.
set_option maxHeartbeats 800000 in
lemma ode : T + A + (-(7 • T + 5 • A) + (9 • A - 9 • T +
    (63 • T - 9 • A + (24 • T * X - 72 • T) * X) * X) * X) * X =
    1 + (9 • (1 : ℤ⟦X⟧) - (36 • (1 : ℤ⟦X⟧) -
      (36 • (1 : ℤ⟦X⟧) - 12 • X) * X) * X) * X := by
  have h : 2 * P * d⁄dX ℤ B = d⁄dX ℤ P * B := by
    rw [← square, sq, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  apply mul_left_cancel₀ (show (4 : ℤ⟦X⟧) ≠ 0 by
    intro e
    have := congrArg constantCoeff e
    rw [map_ofNat, map_zero] at this
    norm_num at this)
  unfold B P at h
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
    derivative_X, Derivation.map_one_eq_zero, d_nat, smul_eq_mul, nsmul_eq_mul] at h
  simp only [T, nsmul_eq_mul]
  push_cast at h ⊢
  linear_combination -h

end Mathar177198

open Mathar177198

theorem OMA.solution : type_of% @OMA.S_oeis_a177198.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have h := congrArg (coeff (m + 1 + 1 + 1 + 1 + 1)) ode
  simp only [map_add, map_sub, map_neg, map_nsmul, coeff_succ_mul_X, coeff_one,
    coeff_X, coeff_T, A, coeff_mk] at h
  simp (disch := omega) only [if_neg, nsmul_eq_mul] at h
  rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
    show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, Nat.add_sub_cancel]
  push_cast at h ⊢
  linear_combination h
