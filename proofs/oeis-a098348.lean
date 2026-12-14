import OMAStatements.S_oeis_a098348
open Finset Nat

open OMA.S_oeis_a098348 Polynomial

private noncomputable def P : ℕ[X] := 1 + X

private noncomputable def Q : ℕ[X] := X + C 2

private theorem weighted (N b : ℕ) :
    (P * Q^N).coeff b =
      ∑ l ∈ range (N+1), (l+1).choose b * N.choose l := by
  have hQ : Q = P+1 := by unfold Q P; rw [map_ofNat C 2]; ring
  rw [hQ, add_pow, mul_sum, Polynomial.finsetSum_coeff]
  apply sum_congr rfl
  intro l _
  simp only [one_pow, mul_one]
  have he : P * (P^l * (N.choose l : ℕ[X])) = C (N.choose l) * P^(l+1) := by
    have hc := C_eq_natCast (R := ℕ) (N.choose l)
    change C (N.choose l) = (N.choose l : ℕ[X]) at hc
    rw [hc, pow_succ]
    ring
  rw [he, coeff_C_mul]
  simp [P, coeff_one_add_X_pow, mul_comm]

private theorem reflected_coeff (b j : ℕ) (hj : j ≤ b) :
    (P * Q^b).coeff (b-j) =
      2^j * ((b+1).choose (j+1) + b.choose (j+1)) := by
  unfold P
  rw [add_mul, one_mul, coeff_add]
  have hmain : (Q^b).coeff (b-j) = 2^j*b.choose j := by
    unfold Q
    rw [coeff_X_add_C_pow, Nat.sub_sub_self hj, Nat.choose_symm hj]
    rfl
  rw [hmain]
  by_cases he : j = b
  · subst j
    simp [choose_succ_self]
  · have hjs : j+1 ≤ b := by omega
    have hd : b-j = (b-(j+1))+1 := by omega
    conv_lhs => rw [hd]
    rw [coeff_X_mul]
    unfold Q
    rw [coeff_X_add_C_pow, Nat.sub_sub_self hjs, Nat.choose_symm hjs, Nat.choose_succ_succ']
    simp only [cast_id, pow_succ]
    ring

private theorem inner_split (r b : ℕ) :
    (∑ l ∈ range (r+b+1), (l+1).choose b * (r+b).choose l) =
      ∑ j ∈ range (r+1), (2^(r-j)*r.choose j) *
        (2^j*((b+1).choose (j+1)+b.choose (j+1))) := by
  rw [← weighted, pow_add]
  have hpow : Q^r =
      ∑ j ∈ range (r+1), C (2^(r-j)*r.choose j) * X^j := by
    conv_lhs => rw [Q, add_pow]
    apply sum_congr rfl
    intro j _
    have hc := C_eq_natCast (R := ℕ) (r.choose j)
    change C (r.choose j) = (r.choose j : ℕ[X]) at hc
    rw [map_mul, map_pow, hc]
    ring
  rw [hpow, ← mul_assoc, mul_sum, sum_mul, Polynomial.finsetSum_coeff]
  apply sum_congr rfl
  intro j _
  have he : P * (C (2^(r-j)*r.choose j)*X^j) * Q^b =
      C (2^(r-j)*r.choose j) * (X^j * (P * Q^b)) := by ring
  rw [he, coeff_C_mul, coeff_X_pow_mul']
  by_cases hj : j ≤ b
  · simp only [if_pos hj, reflected_coeff b j hj]
  · simp [hj, choose_eq_zero_of_lt (by omega : b+1 < j+1),
      choose_eq_zero_of_lt (by omega : b < j+1)]

private theorem onto_eq (m b : ℕ) : ontoWays m b = b.factorial * stirlingSecond m b := by
  induction m generalizing b with
  | zero => cases b <;> simp [ontoWays]
  | succ m ih =>
    cases b with
    | zero => simp [ontoWays]
    | succ b =>
      rw [ontoWays, ih, ih, stirlingSecond_succ_succ, factorial_succ]
      ring

private theorem pointed_eq (m i : ℕ) :
    i.factorial * stirlingSecond (m+1) (i+1) =
      ontoWays m i + ontoWays m (i+1) := by
  rw [onto_eq, onto_eq, stirlingSecond_succ_succ, factorial_succ]
  ring

private theorem sum_pointed (j m : ℕ) :
    (∑ i ∈ range (m+1), (i+1).choose (j+1)*i.factorial*stirlingSecond (m+1) (i+1)) =
      ∑ i ∈ range (m+1), ((i+1).choose (j+1)+i.choose (j+1))*ontoWays m i := by
  simp_rw [mul_assoc, pointed_eq, mul_add, add_mul]
  rw [sum_add_distrib, sum_add_distrib]
  congr 1
  rw [sum_range_succ (fun i => (i+1).choose (j+1)*ontoWays m (i+1)),
    sum_range_succ' (fun i => i.choose (j+1)*ontoWays m i)]
  have hz : ontoWays m (m+1) = 0 := by
    rw [onto_eq, stirlingSecond_eq_zero_of_lt (by omega), mul_zero]
  simp [hz, choose_eq_zero_of_lt (by omega : 0 < j+1)]

theorem OMA.solution : type_of% @OMA.S_oeis_a098348.main := by
  intro r m
  unfold hookCount
  simp_rw [inner_split, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  conv_rhs => rw [← mul_sum, ← mul_sum, sum_pointed, mul_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  ring