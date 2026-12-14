import OMAStatements.S_mo_288164
import Mathlib

namespace Counterexample
lemma zero_count (α : ℝ) (N : ℕ) : OMA.S_mo_288164.count α 0 1 N = 0 := by
  unfold OMA.S_mo_288164.count
  rw [show {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ m : ℕ,
      ⌊(((0 : Polynomial ℤ).eval (n : ℤ) : ℤ) : ℝ) * α⌋ = (m : ℤ) ^ 1 + 1} = ∅ from by
    apply Set.eq_empty_of_forall_notMem
    rintro n ⟨_, _, m, hm⟩
    simp only [Polynomial.eval_zero, Int.cast_zero, zero_mul, Int.floor_zero, pow_one] at hm
    omega]
  simp
end Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288164.main) := by
  intro h
  have ht := h (Real.sqrt 2) irrational_sqrt_two 0 1 (by decide)
  simp only [Counterexample.zero_count, Nat.cast_zero, zero_div] at ht
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds ht)
