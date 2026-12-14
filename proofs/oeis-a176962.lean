import OMAStatements.S_oeis_a176962
import Mathlib

/-!
Proof. `cv`: a (k + 2) = (sum over j of a j * a (k + 1 - j)) + (-1 k + (-1)), read off from the
list definition (`ll`, `lc`: the list `aList n` has length n + 1 and entries a 0, ..., a n). So the
generating function F satisfies (1 - X)^2 (F - 1 - X F^2) = X (1 - 3 * X + X ^ 2), that is
S^2 = 1 - 6 * X + 5 * X ^ 2 + 8 * X ^ 3 - 4 * X ^ 4 for S = (1 - X) (1 - 2 X F). Differentiating and
multiplying by S and substituting S^2 gives a first order linear equation for
F with polynomial coefficients; the recurrence is its coefficient of X^(m+5).
-/

open PowerSeries OMA.S_oeis_a176962

theorem ll : ∀ n, (aList n).length = n + 1
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by simp [aList, ll (n + 1)]

theorem lc (n i : ℕ) (h : i ≤ n) : (aList n).getD i 0 = a i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ n ih =>
    rcases h.eq_or_lt with rfl | h'
    · rfl
    rcases n with _ | n
    · obtain rfl : i = 0 := by omega
      rfl
    · rw [aList, List.getD_append _ _ _ _ (by rw [ll]; omega)]
      exact ih (by omega)

theorem cv (k : ℕ) : a (k + 1 + 1) - ∑ j ∈ Finset.range (k + 1 + 1), a j * a (k + 1 - j) =
    -1 * (k : ℤ) + (-1) := by
  have e : ∀ p ∈ Finset.range (k + 2), (aList (k + 1)).getD p 0 * (aList (k + 1)).getD (k + 1 - p) 0
      = a p * a (k + 1 - p) := fun p hp => by
    rw [Finset.mem_range] at hp
    rw [lc _ _ (by omega), lc _ _ (by omega)]
  change (aList (k + 2)).getD (k + 2) 0 - _ = _
  rw [aList, List.getD_append_right _ _ _ _ (by rw [ll])]
  simp only [ll, Nat.sub_self, List.getD_cons_zero]
  rw [Finset.sum_congr rfl e]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a176962.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : derivative ℤ (OfNat.ofNat k : ℤ⟦X⟧) = 0 :=
    Derivation.map_natCast _ k
  set F : ℤ⟦X⟧ := mk a with hF
  set B : ℤ⟦X⟧ := mk fun n => a (n + 1) - ∑ j ∈ Finset.range (n + 1), a j * a (n - j) with hB
  have e1 : F = 1 + X * (F * F + B) := by
    ext (_ | n)
    · simp [hF, a, aList]
    · rw [map_add, coeff_succ_X_mul, map_add, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [hF, hB]
  have e2 : (1 - X) * ((1 - X) * B) = 1 - 3 * X + X ^ 2 := by
    try simp only [← map_ofNat (C (R := ℤ))]
    ext (_ | _ | _ | n)
    · simp [sub_mul, hB, -eq_intCast]; decide
    · simp [sub_mul, mul_sub, coeff_succ_X_mul, hB, -eq_intCast]; decide
    · simp [sub_mul, mul_sub, coeff_succ_X_mul, hB, -eq_intCast]; decide
    · simp [sub_mul, mul_sub, coeff_succ_X_mul, hB, cv, -eq_intCast]
  have hs : ((1 - X) * (1 - 2 * X * F)) ^ 2 = 1 - 6 * X + 5 * X ^ 2 + 8 * X ^ 3 - 4 * X ^ 4 := by
    linear_combination (-4 * X) * ((1 - X) ^ 2 * e1 + X * e2)
  have f (i : ℕ) : coeff i F = a i := by simp [hF]
  have t (i : ℕ) : coeff i (X * derivative ℤ F) = i * a i := by
    cases i <;> simp [coeff_derivative, hF, mul_comm]
  set S := (1 - X) * (1 - 2 * X * F) with hS
  change S ^ 2 = _ at hs
  have hd := congrArg (derivative ℤ) hs
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at hd
  have E : 2 * (1 - 6 * X + 5 * X ^ 2 + 8 * X ^ 3 - 4 * X ^ 4) * derivative ℤ S
      - (-6 + 10 * X + 24 * X ^ 2 - 16 * X ^ 3) * S = 0 := by
    rw [← hs]
    linear_combination S * hd
  rw [hS] at E
  simp [Derivation.leibniz, z] at E
  simp only [← map_ofNat (C (R := ℤ))] at E
  have c := congrArg (coeff (m + 5)) E
  simp [mul_add, mul_sub, add_mul, sub_mul, mul_assoc, pow_succ, t, f, coeff_X, -eq_intCast] at c ⊢
  linarith
