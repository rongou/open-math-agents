import OMAStatements.S_oeis_a370691
import Mathlib

open OMA.S_oeis_a370691 Polynomial Chebyshev

def Q (n : ℕ) : ℚ := ∑ k ∈ Finset.range (n + 1), (-1) ^ (k / 2) / (2 * k + 1) ^ 3

theorem L : ∀ k : ℕ, eval √2 (S ℝ (2 * k)) = (-1) ^ (k / 2)
  | 0 | 1 => by norm_num [S_two]
  | k + 2 => by
    simp [L k, pow_add, (by
      linear_combination (norm := ring_nf) S_add_two ℝ (2 * k + 2) + X * S_add_two ℝ (2 * k + 1) + S_add_two ℝ (2 * k) :
      S ℝ (2 * (k + 2)) = (X ^ 2 - 2) * S ℝ (2 * k + 2) - S ℝ (2 * k))]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a370691.main) := by
  have A n : A128507 n = (Q n).den := by
    have e : r n = Q n := by simp [r, Q, L]
    have h : ∃ q : ℚ, q = r n := ⟨_, e.symm⟩
    rw [A128507, dif_pos h, Rat.cast_inj.1 (h.choose_spec.trans e)]
  simp [A]
  refine ⟨⟨1, ?_⟩, 57, ?_⟩ <;> decide +kernel
