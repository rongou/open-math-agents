import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R2_H2_R1

-- Step CollatzConjecture.collatz_conjecture.R3.H2.R2.H2.R1.H1
-- Credit: @shingokmg
-- Method: for b = 24m + 13 take u = (4b - 1)/3 = 32m + 17 (u ↦ 4b ↦ 2b ↦ b) when m % 3 ≠ 2,
-- and u = (16b - 1)/3 = 384j + 325 (u ↦ 16b ↦ 8b ↦ 4b ↦ 2b ↦ b) when m = 3j + 2.

open CollatzConjecture

namespace OMA.P_CollatzConjecture_collatz_conjecture_R3_H2_R2_H2_R1_H1

lemma ce (x : ℕ) (h : x % 2 = 0) : collatzStep x = x / 2 := by
  simp [collatzStep, Nat.even_iff.mpr h]

lemma co (x : ℕ) (h : x % 2 = 1) : collatzStep x = 3 * x + 1 := by
  have : ¬ Even x := by rw [Nat.not_even_iff_odd, Nat.odd_iff]; exact h
  simp [collatzStep, this]

end OMA.P_CollatzConjecture_collatz_conjecture_R3_H2_R2_H2_R1_H1

open OMA.P_CollatzConjecture_collatz_conjecture_R3_H2_R2_H2_R1_H1 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R2_H2_R1.H1 := by
  intro b hb
  obtain ⟨m, rfl⟩ : ∃ m, b = 24 * m + 13 := ⟨b / 24, by omega⟩
  by_cases hm : m % 3 = 2
  · obtain ⟨j, rfl⟩ : ∃ j, m = 3 * j + 2 := ⟨m / 3, by omega⟩
    refine ⟨384 * j + 325, 5, Or.inr (Or.inr (by omega)), le_rfl, ?_⟩
    rw [Function.iterate_succ_apply, co _ (by omega), Function.iterate_succ_apply, ce _ (by omega),
      Function.iterate_succ_apply, ce _ (by omega), Function.iterate_succ_apply, ce _ (by omega),
      Function.iterate_succ_apply, ce _ (by omega), Function.iterate_zero_apply]
    omega
  · refine ⟨32 * m + 17, 3, ?_, by norm_num, ?_⟩
    · omega
    rw [Function.iterate_succ_apply, co _ (by omega), Function.iterate_succ_apply, ce _ (by omega),
      Function.iterate_succ_apply, ce _ (by omega), Function.iterate_zero_apply]
    omega
