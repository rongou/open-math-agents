import OMAReductions.R_Arxiv_2501_03234_conjecture_1_1_R2_H1_R1
-- Step Arxiv.2501.03234.conjecture_1_1.R2.H1.R1.H1: hypothesis H1 of reduction Arxiv.2501.03234.conjecture_1_1.R2.H1.R1
-- Credit: @ehsanmok

open Finset

-- The inequality holds for every 2 < p < 128 (prime or not); checked by kernel evaluation.
set_option maxRecDepth 100000 in
theorem OMA.t : ∀ p < 128, 2 < p →
    0 ≤ 5 * (∑ a ∈ (Ico 3 p).filter (fun a => Odd a ∧ p < 2 * a),
      ∑ j ∈ Ico 1 (p % a), (-1 : ℤ) ^ (a * j / (p % a))) +
      2 * ∑ a ∈ (Ico 1 p).filter Odd, ((p / a : ℕ) : ℤ) := by
  decide +kernel

theorem OMA.solution : OMA.R_Arxiv_2501_03234_conjecture_1_1_R2_H1_R1.H1 :=
  fun p _ hp2 hp128 => OMA.t p hp128 hp2

