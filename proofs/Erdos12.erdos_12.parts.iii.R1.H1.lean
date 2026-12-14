import OMAReductions.R_Erdos12_erdos_12_parts_iii_R1
import Mathlib

open Finset Classical in
theorem OMA.solution : OMA.R_Erdos12_erdos_12_parts_iii_R1.H1 := by
  intro A hA
  rw [show (fun n : A => (1 / (n : ℝ))) = (fun n : ℕ => 1 / (n : ℝ)) ∘ Subtype.val from rfl, summable_subtype_iff_indicator]
  have g0 : ∀ n, 0 ≤ A.indicator (fun n : ℕ => 1 / (n : ℝ)) n := Set.indicator_nonneg fun _ _ => by positivity
  refine summable_of_sum_range_le g0 fun N => (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 Nat.lt_two_pow_self.le) fun i _ _ => g0 i).trans (le_trans ?_ (hA.sum_le_tsum (range N) fun k _ => by positivity))
  induction N with
  | zero => simp [Set.indicator_apply]
  | succ K ih =>
    rw [← sum_range_add_sum_Ico _ (Nat.pow_le_pow_right two_pos K.le_succ), sum_range_succ]
    refine add_le_add ih ((sum_le_sum (g := fun n => (if n ∈ A then 1 else 0 : ℝ) / 2 ^ K) fun n hn => ?_).trans (by simp [← sum_div, sum_boole]))
    simp only [Set.indicator_apply]
    split_ifs
    · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (mem_Ico.1 hn).1)
    · simp
