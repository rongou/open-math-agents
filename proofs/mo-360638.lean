import OMAStatements.S_mo_360638
import Mathlib

open OMA.S_mo_360638


theorem OMA.solution : type_of% @OMA.S_mo_360638.main := by
  intro a x ha ha1
  have hb : ∀ n, |orbit a x n| ≤ a ^ n * |x| := by
    intro n
    induction n with
    | zero => simp [orbit]
    | succ n ih =>
      simp only [orbit, step]
      split_ifs
      · rw [abs_zero]; positivity
      · rw [abs_mul, abs_of_pos ha, pow_succ]
        nlinarith
  refine ⟨hb, ?_⟩
  have h0 : Filter.Tendsto (fun n => a ^ n * |x|) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha1).mul_const |x|
  exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hb n) h0
