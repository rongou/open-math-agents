import OMAReductions.R_Green69_green_69_R2
import Mathlib

namespace Green69R2H1

private theorem solve_H1 : OMA.R_Green69_green_69_R2.H1 := by
  intro hcore k δ hδ
  obtain ⟨a, ha⟩ := exists_nat_one_div_lt hδ
  obtain ⟨m, hm⟩ := hcore k a
  have ha1_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine ⟨1 / ((m : ℝ) + 1), by positivity, fun A hline hdens => ?_⟩
  have hA_nat : A.card ^ 2 ≤ (a + 1) * Green69.numPairsWithThird A := by
    have h1 : (1 / ((a : ℝ) + 1)) * (A.card : ℝ) ^ 2 ≤ (Green69.numPairsWithThird A : ℝ) := by
      have hle : (1 / ((a : ℝ) + 1)) * (A.card : ℝ) ^ 2 ≤ δ * (A.card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_of_lt ha) (sq_nonneg _)
      exact le_trans hle hdens
    have h2 : (A.card : ℝ) ^ 2 ≤ ((a : ℝ) + 1) * (Green69.numPairsWithThird A : ℝ) := by
      rw [one_div_mul_eq_div, div_le_iff₀ ha1_pos] at h1
      linarith
    have h3 : ((A.card ^ 2 : ℕ) : ℝ) ≤ (((a + 1) * Green69.numPairsWithThird A : ℕ) : ℝ) := by
      push_cast
      exact h2
    exact_mod_cast h3
  obtain ⟨S, hSA, hS_card, hS_cub⟩ := hm A hline hA_nat
  refine ⟨S, hSA, ?_, hS_cub⟩
  have hreal : (A.card : ℝ) ≤ ((m : ℝ) + 1) * (S.card : ℝ) := by
    have h1 : (A.card : ℝ) ≤ (((m + 1) * S.card : ℕ) : ℝ) := by exact_mod_cast hS_card
    push_cast at h1
    exact h1
  rw [one_div_mul_eq_div, div_le_iff₀ hm1_pos]
  linarith

end Green69R2H1

theorem OMA.solution : OMA.R_Green69_green_69_R2.H1 :=
  Green69R2H1.solve_H1
