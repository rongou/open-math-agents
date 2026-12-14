import OMAStatements.S_oeis_a025165
import Mathlib

open OMA.S_oeis_a025165 in
theorem OMA.solution : type_of% @OMA.S_oeis_a025165.main := by
  have e : ∀ j : ℕ, j % 2 = 0 → a (j + 2) = a (j + 1) - (j + 1) * a j := fun j h => by
    obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
    simp only [a, hermiteOne, (by omega : (2 * m + 2) / 2 = m + 1), (by omega : (2 * m + 1) / 2 = m),
      (by omega : 2 * m / 2 = m)]
    push_cast
    field_simp
    ring
  have o : ∀ j : ℕ, j % 2 = 1 → a (j + 2) = 2 * a (j + 1) - (j + 1) * a j := fun j h => by
    obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
    simp only [a, hermiteOne, (by omega : (2 * m + 1 + 2) / 2 = m + 1), (by omega : (2 * m + 1 + 1) / 2 = m + 1),
      (by omega : (2 * m + 1) / 2 = m)]
    push_cast
    field_simp
    ring
  intro n a
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  rw [(rfl : k + 5 - 1 = k + 4), (rfl : k + 5 - 2 = k + 3), (rfl : k + 5 - 3 = k + 2), (rfl : k + 5 - 4 = k + 1), (rfl : k + 5 - 5 = k)]
  push_cast
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have b := e k h
    have c := o (k + 1) (by omega)
    have d := e (k + 2) (by omega)
    have f := o (k + 3) (by omega)
    push_cast at b c d f
    linear_combination f + 3 * d + ((k : ℚ) + 4) * c + ((k : ℚ) + 2) * b
  · have b := o k h
    have c := e (k + 1) (by omega)
    have d := o (k + 2) (by omega)
    have f := e (k + 3) (by omega)
    push_cast at b c d f
    linear_combination f + 2 * d + ((k : ℚ) + 5) * c + ((k : ℚ) + 2) * b

