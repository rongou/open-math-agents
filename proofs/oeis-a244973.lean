import OMAStatements.S_oeis_a244973
open Finset

open OMA.S_oeis_a244973 in
theorem OMA.solution : type_of% @OMA.S_oeis_a244973.main := by
  have vand : ∀ m j : ℕ, ∑ i ∈ range (m + 1), m.choose i * j.choose i = (m + j).choose j := by
    intro m j
    have h := Nat.add_choose_eq j m m
    rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun p q => j.choose p * m.choose q) m] at h
    rw [add_comm m j, Nat.choose_symm_add, h]
    refine sum_congr rfl (fun i hi => ?_)
    rw [Nat.choose_symm (Nat.lt_succ_iff.mp (mem_range.mp hi)), mul_comm]
  have key : ∀ n j : ℕ, j ≤ n →
      ∑ k ∈ range (n + 1), n.choose k * k.choose j ^ 2 * (2 * j).choose k =
        n.choose j ^ 2 * (2 * j).choose j := by
    intro n j hj
    rw [← sum_range_add_sum_Ico _ (show j ≤ n + 1 by omega)]
    rw [sum_eq_zero (fun k hk => by
      rw [Nat.choose_eq_zero_of_lt (mem_range.mp hk)]; simp), zero_add,
      sum_Ico_eq_sum_range]
    have hterm : ∀ i ∈ range (n + 1 - j),
        n.choose (j + i) * (j + i).choose j ^ 2 * (2 * j).choose (j + i) =
          n.choose j * (2 * j).choose j * ((n - j).choose i * j.choose i) := by
      intro i hi
      have e1 := Nat.choose_mul (n := n) (Nat.le_add_right j i)
      rw [Nat.add_sub_cancel_left] at e1
      have e2 : (2 * j).choose (j + i) * (j + i).choose j = (2 * j).choose j * j.choose i := by
        rcases le_or_gt i j with h | h
        · have := Nat.choose_mul (n := 2 * j) (Nat.le_add_right j i)
          rw [Nat.add_sub_cancel_left, show 2 * j - j = j by omega] at this
          exact this
        · rw [Nat.choose_eq_zero_of_lt (show 2 * j < j + i by omega), Nat.choose_eq_zero_of_lt h]
          simp
      calc n.choose (j + i) * (j + i).choose j ^ 2 * (2 * j).choose (j + i)
          = (n.choose (j + i) * (j + i).choose j) * ((2 * j).choose (j + i) * (j + i).choose j) := by
            ring
        _ = n.choose j * (2 * j).choose j * ((n - j).choose i * j.choose i) := by
            rw [e1, e2]; ring
    rw [sum_congr rfl hterm, ← mul_sum, show n + 1 - j = (n - j) + 1 by omega, vand,
      Nat.sub_add_cancel hj]
    ring
  intro n
  unfold a b
  have step1 : ∀ k ∈ range (n + 1),
      (n.choose k : ℤ) * ∑ j ∈ range (k + 1),
        (-1 : ℤ) ^ j * (k.choose j : ℤ) ^ 2 * ((2 * j).choose k : ℤ) =
      ∑ j ∈ range (n + 1),
        (n.choose k : ℤ) * ((-1 : ℤ) ^ j * (k.choose j : ℤ) ^ 2 * ((2 * j).choose k : ℤ)) := by
    intro k hk
    rw [mul_sum]
    apply sum_subset
      (range_subset_range.2 (by have := mem_range.mp hk; omega))
    intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (show k < j by have := mem_range.not.mp hj; omega)]
    simp
  rw [sum_congr rfl step1, sum_comm]
  refine sum_congr rfl (fun j hj => ?_)
  have hk := key n j (by have := mem_range.mp hj; omega)
  have hz : (∑ k ∈ range (n + 1),
      (n.choose k : ℤ) * (k.choose j : ℤ) ^ 2 * ((2 * j).choose k : ℤ)) =
      (n.choose j : ℤ) ^ 2 * ((2 * j).choose j : ℤ) := by exact_mod_cast hk
  rw [mul_assoc, ← hz, mul_sum]
  refine sum_congr rfl (fun k _ => ?_)
  ring
