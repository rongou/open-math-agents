import OMAStatements.S_oeis_a099576
import Mathlib

namespace R099576

open OMA.S_oeis_a099576 Finset

theorem hs (n M : ℕ) : ∑ j ∈ range M, (n + j).choose n = (n + M).choose (n + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, ih, ← add_assoc, Nat.choose_succ_succ' (n + M) n]; ring

theorem ha (n : ℕ) : a n = ∑ k ∈ range (n + 1), (n + 1 + k / 2).choose (n + 1) :=
  sum_congr rfl fun k _ => by
    rw [show n + 1 + k / 2 = n + (k / 2 + 1) by omega, ← hs]
    exact sum_congr rfl fun j _ => Nat.choose_symm_add.symm

theorem pair (f : ℕ → ℕ) (m : ℕ) : ∑ k ∈ range (2 * m), f (k / 2) = 2 * ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
    simp only [sum_range_succ]
    rw [ih, show (2 * m + 1) / 2 = m by omega, show 2 * m / 2 = m by omega]
    ring

theorem a_even (m : ℕ) :
    a (2 * m) = 2 * (3 * m + 1).choose (2 * m + 2) + (3 * m + 1).choose (2 * m + 1) := by
  rw [ha, sum_range_succ, pair fun i => (2 * m + 1 + i).choose (2 * m + 1), hs,
    show 2 * m / 2 = m by omega, show 2 * m + 1 + m = 3 * m + 1 by ring]

theorem a_odd (m : ℕ) : a (2 * m + 1) = 2 * (3 * m + 3).choose (2 * m + 3) := by
  rw [ha, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pair fun i => (2 * (m + 1) + i).choose (2 * (m + 1)),
    hs, show 2 * (m + 1) + (m + 1) = 3 * m + 3 by ring, show 2 * (m + 1) + 1 = 2 * m + 3 by ring]

theorem g1 (m : ℕ) : (3 * m + 2 : ℚ) * (3 * m + 1).choose (2 * m + 1) =
    (3 * m + 2).choose (2 * m + 2) * (2 * m + 2) := by
  exact_mod_cast Nat.add_one_mul_choose_eq (3 * m + 1) (2 * m + 1)

theorem g2 (m : ℕ) : (3 * m + 3 : ℚ) * (3 * m + 2).choose (2 * m + 2) =
    (3 * m + 3).choose (2 * m + 3) * (2 * m + 3) := by
  exact_mod_cast Nat.add_one_mul_choose_eq (3 * m + 2) (2 * m + 2)

theorem g3 (m : ℕ) : ((3 * m + 3).choose (2 * m + 3) : ℚ) * (3 * m + 4) =
    (3 * m + 4).choose (2 * m + 3) * (m + 1) := by
  have h := Nat.choose_mul_succ_eq (3 * m + 3) (2 * m + 3)
  rw [show 3 * m + 3 + 1 - (2 * m + 3) = m + 1 by omega] at h
  exact_mod_cast h

theorem qe (m : ℕ) :
    (a (2 * m) : ℚ) = (2 * m + 1) * (3 * m + 1).choose (2 * m + 1) / (m + 1) := by
  have h := Nat.choose_succ_right_eq (3 * m + 1) (2 * m + 1)
  rw [show 3 * m + 1 - (2 * m + 1) = m by omega] at h
  have g : ((3 * m + 1).choose (2 * m + 2) : ℚ) * (2 * m + 2) = (3 * m + 1).choose (2 * m + 1) * m := by
    exact_mod_cast h
  rw [eq_div_iff (by positivity), a_even]
  push_cast
  linear_combination g

theorem qo (m : ℕ) :
    (a (2 * m + 1) : ℚ) = 3 * (3 * m + 2) * (3 * m + 1).choose (2 * m + 1) / (2 * m + 3) := by
  rw [eq_div_iff (by positivity), a_odd]
  push_cast
  linear_combination -2 * g2 m - 3 * g1 m

theorem qs (m : ℕ) : ((3 * (m + 1) + 1).choose (2 * (m + 1) + 1) : ℚ) =
    (3 * m + 1).choose (2 * m + 1) * ((3 * m + 2) * (3 * m + 3) * (3 * m + 4)) /
      ((m + 1) * (2 * m + 2) * (2 * m + 3)) := by
  rw [show 3 * (m + 1) + 1 = 3 * m + 4 by ring, show 2 * (m + 1) + 1 = 2 * m + 3 by ring,
    eq_div_iff (by positivity)]
  linear_combination -(2 * (m : ℚ) + 2) * (2 * m + 3) * g3 m - (3 * (m : ℚ) + 4) * (2 * m + 2) * g2 m -
    (3 * (m : ℚ) + 3) * (3 * m + 4) * g1 m

end R099576

open R099576 in
theorem OMA.solution : type_of% @OMA.S_oeis_a099576.main := by
  intro n hn
  rw [← Int.cast_inj (α := ℚ)]
  push_cast
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m + 2 ∨ n = 2 * m + 3 := ⟨(n - 2) / 2, by omega⟩
  · have h0 := qe (m + 1)
    rw [qs, show 2 * (m + 1) = 2 * m + 2 by ring] at h0
    rw [show 2 * m + 2 - 1 = 2 * m + 1 by omega, show 2 * m + 2 - 2 = 2 * m by omega, h0, qo, qe]
    push_cast
    field_simp
    ring
  · have h0 := qe (m + 1)
    have h1 := qo (m + 1)
    rw [qs, show 2 * (m + 1) = 2 * m + 2 by ring] at h0
    rw [qs, show 2 * (m + 1) + 1 = 2 * m + 3 by ring] at h1
    rw [show 2 * m + 3 - 1 = 2 * m + 2 by omega, show 2 * m + 3 - 2 = 2 * m + 1 by omega, h1, h0, qo]
    push_cast
    field_simp
    ring
