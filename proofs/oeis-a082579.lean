import OMAStatements.S_oeis_a082579

open Finset Nat OMA.S_oeis_a082579

private theorem fallingPeriod (k x i : ℕ) :
    ((x + k).descFactorial i : ZMod k) = (x.descFactorial i : ZMod k) := by
  induction i with
  | zero => simp
  | succ i ih =>
    simp only [descFactorial_succ, Nat.cast_mul, ih]
    by_cases h : i ≤ x
    · rw [show x + k - i = x - i + k by omega]
      simp
    · simp [descFactorial_of_lt (lt_of_not_ge h)]

private def term (i n : ℕ) : ℕ := n.descFactorial i * (n + (n - i) - 1).choose i

private theorem expansion (n : ℕ) : a n = ∑ i ∈ range (n + 1), term i n := by
  rw [a, ← sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  rw [show n + 1 - 1 - i = n - i by omega, show n - (n - i) = i by omega,
    term, descFactorial_eq_div (by omega : i ≤ n)]

private theorem exchange (n m i : ℕ) :
    n.descFactorial i * m.choose i = n.choose i * m.descFactorial i := by
  simp only [descFactorial_eq_factorial_mul_choose]
  ring

private theorem termPeriod (k n i : ℕ) :
    (term i (n + k) : ZMod k) = (term i n : ZMod k) := by
  obtain rfl | hi := Nat.eq_zero_or_pos i
  · simp [term]
  by_cases h : i ≤ n
  · have hn : n + k + (n + k - i) - 1 = n + (n - i) - 1 + k + k := by omega
    simp only [term, hn]
    rw [exchange, Nat.cast_mul, fallingPeriod, fallingPeriod, ← Nat.cast_mul, ← exchange]
    simp only [Nat.cast_mul, fallingPeriod]
  · simp [term, fallingPeriod, descFactorial_of_lt (lt_of_not_ge h)]

theorem OMA.solution : type_of% @OMA.S_oeis_a082579.main := by
  intro k _ n
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ k).mp
  push_cast
  symm
  rw [expansion, expansion, Nat.cast_sum, Nat.cast_sum]
  calc
    _ = ∑ i ∈ range (n + k + 1), (term i n : ZMod k) := sum_congr rfl fun i _ => termPeriod k n i
    _ = _ := by
      symm
      refine sum_subset (range_mono (by omega)) ?_
      intro i _ hi
      simp only [mem_range] at hi
      simp [term, descFactorial_of_lt (by omega : n < i)]
