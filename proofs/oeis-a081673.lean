import OMAStatements.S_oeis_a081673

/-! We use @eliayousf's central-trinomial certificate from PR #29614. -/

namespace OMA.S_oeis_a081673

open Finset

private def q0 (n j : ℕ) : ℤ := (n.choose (2 * j) : ℤ) * ((2 * j).choose j : ℤ)

private def q1 (n : ℕ) : ℤ := ∑ j ∈ range (n / 2 + 1), q0 n j

private theorem q2 {n j : ℕ} (h : n < 2 * j) : q0 n j = 0 := by
  simp [q0, Nat.choose_eq_zero_of_lt h]

private theorem q3 {n m : ℕ} (h : n < m) : q1 n = ∑ j ∈ range m, q0 n j := by
  apply sum_subset (range_mono (by omega))
  intro j _ hj
  simp only [mem_range, not_lt] at hj
  exact q2 (by omega)

private theorem q4 (n : ℕ) : a n = 3 ^ n - 1 + q1 n := rfl

private theorem q5 (n j : ℕ) :
    ((n : ℤ) + 1) * q0 n j = ((n : ℤ) + 1 - 2 * (j : ℤ)) * q0 (n + 1) j := by
  by_cases h : 2 * j ≤ n + 1
  · have hh : (n.choose (2 * j) : ℤ) * ((n : ℤ) + 1) =
        ((n + 1).choose (2 * j) : ℤ) * ((n + 1 - 2 * j : ℕ) : ℤ) := by
      exact_mod_cast Nat.choose_mul_succ_eq n (2 * j)
    push_cast [Nat.cast_sub h] at hh
    unfold q0
    linear_combination ((2 * j).choose j : ℤ) * hh
  · rw [q2 (by omega : n < 2 * j), q2 (by omega : n + 1 < 2 * j)]
    simp

private theorem q6 (n j : ℕ) :
    ((n : ℤ) + 1) * (n.choose j : ℤ) = ((n + 1).choose (j + 1) : ℤ) * ((j : ℤ) + 1) := by
  exact_mod_cast Nat.add_one_mul_choose_eq n j

private theorem q7 (n j : ℕ) :
    ((n : ℤ) + 2) * ((n : ℤ) + 1) * q0 n j =
      ((j : ℤ) + 1) ^ 2 * q0 (n + 2) (j + 1) := by
  have hrow1 := q6 n (2 * j)
  have hrow2 := q6 (n + 1) (2 * j + 1)
  have hmiddle1 := q6 (2 * j) j
  rw [Nat.choose_symm_half] at hmiddle1
  have hmiddle2 := q6 (2 * j + 1) j
  push_cast at hrow1 hrow2 hmiddle1 hmiddle2
  unfold q0
  rw [show 2 * (j + 1) = 2 * j + 2 by omega]
  linear_combination ((2 * j).choose j : ℤ) *
      (((n : ℤ) + 2) * hrow1 + (2 * (j : ℤ) + 1) * hrow2) +
    ((n + 2).choose (2 * j + 2) : ℤ) *
      ((2 * (j : ℤ) + 2) * hmiddle1 + ((j : ℤ) + 1) * hmiddle2)

private theorem q8 (n j : ℕ) :
    ((n : ℤ) + 2) * (((n : ℤ) + 2) * q0 (n + 2) j -
      (2 * ((n : ℤ) + 2) - 1) * q0 (n + 1) j -
      3 * ((n : ℤ) + 1) * q0 n j) =
    4 * ((j : ℤ) ^ 2 * q0 (n + 2) j - ((j : ℤ) + 1) ^ 2 * q0 (n + 2) (j + 1)) := by
  have hup := q5 (n + 1) j
  have hlow := q5 n j
  push_cast at hup
  linear_combination -((n : ℤ) + 2 + 2 * (j : ℤ)) * hup +
    ((n : ℤ) + 2) * hlow - 4 * q7 n j

private theorem q9 (n : ℕ) :
    ((n : ℤ) + 2) * q1 (n + 2) -
      (2 * ((n : ℤ) + 2) - 1) * q1 (n + 1) -
      3 * ((n : ℤ) + 1) * q1 n = 0 := by
  let boundary (j : ℕ) : ℤ := (j : ℤ) ^ 2 * q0 (n + 2) j
  apply mul_left_cancel₀ (show (n : ℤ) + 2 ≠ 0 by omega)
  rw [mul_zero]
  calc
    _ = ∑ j ∈ range (n + 3), ((n : ℤ) + 2) * (((n : ℤ) + 2) * q0 (n + 2) j -
        (2 * ((n : ℤ) + 2) - 1) * q0 (n + 1) j - 3 * ((n : ℤ) + 1) * q0 n j) := by
      simp (disch := omega) only [q3 (m := n + 3), mul_sub, mul_sum, sum_sub_distrib]
    _ = 4 * (∑ j ∈ range (n + 3), (boundary j - boundary (j + 1))) := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by
        simpa only [boundary, Nat.cast_add, Nat.cast_one] using q8 n j
    _ = 0 := by
      rw [sum_range_sub']
      simp [boundary, q2 (by omega : n + 2 < 2 * (n + 3))]

end OMA.S_oeis_a081673

open OMA.S_oeis_a081673 in
theorem OMA.solution : type_of% @OMA.S_oeis_a081673.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 4 := ⟨n - 4, by omega⟩
  simp only [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
    show k + 4 - 3 = k + 1 by omega, show k + 4 - 4 = k by omega, q4,
    Nat.cast_add, Nat.cast_ofNat, pow_add]
  have hhigh := q9 (k + 2)
  have hmid := q9 (k + 1)
  have hlow := q9 k
  push_cast at hhigh hmid
  linear_combination (2 * ((k : ℤ) + 4) - 7) * hhigh +
    (26 - 8 * ((k : ℤ) + 4)) * hmid + 3 * (2 * ((k : ℤ) + 4) - 5) * hlow
