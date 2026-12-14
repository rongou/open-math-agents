import OMAStatements.S_arxiv_1805_06848
import Mathlib
open OMA.S_arxiv_1805_06848
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1805_06848.main) := by
  intro h
  obtain ⟨K, hK⟩ := h (1/2) (by norm_num)
  classical
  have := hK (K+3) 1 (K+3) (by omega) one_pos (lt_of_lt_of_le (by decide) (Nat.choose_le_choose 2 (by omega : 3 ≤ K+3))) (SimpleGraph.fromRel fun a b => a = 0 ∧ b = 1)
  rw [show (Finset.univ : Finset (Fin (K+3))).powersetCard (K+3) = {Finset.univ} by simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin (K+3))), Finset.filter_singleton, if_pos] at this
  · simp only [Finset.card_singleton, Nat.choose_self, Nat.cast_one, mul_one] at this
    linarith [one_div_lt_one_div_of_lt two_pos (by linarith [Real.exp_one_gt_d9] : (2:ℝ) < Real.exp 1)]
  · refine Finset.card_eq_one.2 ⟨(0, 1), ?_⟩
    ext ⟨a, b⟩
    simp
    simp only [Fin.lt_def, Fin.ext_iff, Fin.val_zero, Fin.val_one]
    omega
