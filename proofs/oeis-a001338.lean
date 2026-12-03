import OMAStatements.S_oeis_a001338

/-! The first differences of a are the factorial-weighted binomial sums e.
Expanding successive terms with the two sum recurrences reduces the claimed identity to ring algebra. -/

-- First solve: @sntntHb (#32775). Previous shorter proof: @titoreinaldo (#44121).
open OMA.S_oeis_a001338

namespace P_oeis_a001338

def b (n : ℕ) : ℤ := ∑ k ∈ Finset.range n, (k.factorial : ℤ) * (n.choose (k + 1) : ℤ)

def e (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n + 1), (k.factorial : ℤ) * (n.choose k : ℤ)

lemma a_eq (n : ℕ) : a (n + 1) = -1 + b (n + 1) := by
  simp only [a, b, Nat.add_one_ne_zero, if_false]
  congr 1
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_comm]

lemma b_succ (n : ℕ) : b (n + 1) = b n + e n := by
  unfold b e
  simp only [Nat.choose_succ_succ, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ (fun k => (k.factorial : ℤ) * (n.choose (k + 1) : ℤ)) n]
  simp [add_comm]

lemma e_succ (n : ℕ) : e (n + 1) = ((n : ℤ) + 1) * e n + 1 := by
  unfold e
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.factorial_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have h := congrArg (fun x : ℕ => (x : ℤ)) (Nat.add_one_mul_choose_eq n k)
  rw [Nat.factorial_succ]
  push_cast at h ⊢
  linear_combination (- (k.factorial : ℤ)) * h

end P_oeis_a001338

open P_oeis_a001338

theorem OMA.solution : type_of% @OMA.S_oeis_a001338.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 4 m,
    show m + 4 - 1 = m + 3 by omega,
    show m + 4 - 2 = m + 2 by omega,
    show m + 4 - 3 = m + 1 by omega]
  simp only [a_eq, b_succ, e_succ, Nat.cast_add, Nat.cast_one]
  ring
