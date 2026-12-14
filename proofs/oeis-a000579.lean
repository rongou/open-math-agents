import OMAStatements.S_oeis_a000579

open Finset OMA.S_oeis_a000579

private theorem shiftedChoose (n a b : ℕ) (hab : a ≤ b) :
    ∑ j ∈ range (n + 1), (j + a).choose b = (n + a + 1).choose (b + 1) := by
  induction n with
  | zero => simp [Nat.choose_succ_succ', Nat.choose_eq_zero_of_lt (by omega : a < b + 1)]
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.succ_add, add_comm]
    exact (Nat.choose_succ_succ' _ _).symm

private theorem weightedChoose (n r : ℕ) :
    ∑ x ∈ range (n + 1), x * (n - x + r).choose (2 * r) =
      (n + r + 1).choose (2 * r + 2) := by
  induction n with
  | zero => simp [Nat.choose_eq_zero_of_lt (by omega : r + 1 < 2 * r + 2)]
  | succ n ih =>
    rw [sum_range_succ']
    simp only [zero_mul, add_zero, Nat.succ_sub_succ_eq_sub, add_one_mul, sum_add_distrib, ih]
    have h := sum_range_reflect (fun i => (i + r).choose (2 * r)) (n + 1)
    simp only [Nat.add_sub_cancel] at h
    rw [h, shiftedChoose n r (2 * r) (by omega), Nat.succ_add, add_comm]
    exact (Nat.choose_succ_succ' _ _).symm

-- One weighted summation removes a variable and raises the lower index by two.
private def coefficient (n s r : ℕ) : ℕ :=
  if s ≤ n then (n - s + r).choose (2 * r) else 0

private theorem sumCoefficient (n s r : ℕ) :
    ∑ x ∈ range (n + 1), x * coefficient n (s + x) r = coefficient n s (r + 1) := by
  simp_rw [coefficient, mul_ite, mul_zero, ← sum_filter]
  by_cases hs : s ≤ n
  · rw [if_pos hs, ← Nat.add_assoc, Nat.mul_add, Nat.mul_one, ← weightedChoose (n - s) r]
    refine sum_congr ?_ (fun x _ => by rw [Nat.sub_sub])
    ext x
    simp only [mem_filter, mem_range]
    omega
  · rw [if_neg hs]
    exact sum_eq_zero fun x hx => (hs (by have := (mem_filter.mp hx).2; omega)).elim

theorem OMA.solution : type_of% @OMA.S_oeis_a000579.main := by
  intro n
  unfold weightedTripleSimplexSum
  have term (k l m : ℕ) :
      (if k + l + m ≤ n then k * l * m else 0) =
        k * l * (m * coefficient n (k + l + m) 0) := by
    by_cases h : k + l + m ≤ n <;> simp [coefficient, h]
  simp_rw [term, mul_assoc, ← mul_sum, sumCoefficient]
  simpa [coefficient] using (sumCoefficient n 0 2).symm
