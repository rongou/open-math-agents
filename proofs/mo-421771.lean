import OMAStatements.S_mo_421771
import Mathlib
open OMA.S_mo_421771
theorem OMA.solution : type_of% @OMA.S_mo_421771.main := by
  intro d hd q hq hh Ω _ w hw hs a lim
  have G (d) : ∀ f : (Fin d → ℤ) → ℝ, (∀ s, f s ≤ 1) → ∀ s : Fin d → ℤ, (∀ i, s i = 1 ∨ s i = -1) → avg q d f ≤ 1 - q ^ d * (1 - f s) := by
    induction d with
    | zero => intro f _ s _; simp [avg, Subsingleton.elim s fun _ => 1]
    | succ d ih =>
      intro f hf s h
      have A := ih (fun t => f (Fin.cons 1 t)) (fun _ => hf _) (Fin.tail s) fun i => h i.succ
      have B := ih (fun t => f (Fin.cons (-1) t)) (fun _ => hf _) (Fin.tail s) fun i => h i.succ
      have P := pow_nonneg hq.le d
      have X := sub_nonneg.2 (hf (Fin.cons 1 (Fin.tail s)))
      have Y := sub_nonneg.2 (hf (Fin.cons (-1) (Fin.tail s)))
      rw [← Fin.cons_self_tail s, pow_succ]
      simp only [avg]
      rcases h 0 with e | e <;> rw [e] <;> nlinarith [mul_le_mul_of_nonneg_left A (by linarith : 0 ≤ 1 - q), mul_le_mul_of_nonneg_left B hq.le, mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 - 2 * q) P) X, mul_nonneg (mul_nonneg hq.le P) X, mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 - 2 * q) P) Y, mul_nonneg (mul_nonneg hq.le P) Y]
  have H (n) (x : Ω n) : avg q d (win (a n x)) ≤ 1 - q ^ d := by
    have := G d (win (a n x)) (fun t => by unfold win; split <;> norm_num) (fun i => if 0 < a n x i then -1 else 1) fun i => by split <;> simp
    have hn : ∑ i, (if 0 < a n x i then -1 else 1) * a n x i ≤ 0 := Finset.sum_nonpos fun i _ => by split <;> omega
    simp only [win] at this; rw [if_neg (not_lt.2 hn)] at this; simpa using this
  have E n : ∑ x, w n x * avg q d (win (a n x)) ≤ 1 - q ^ d := (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (H n x) (hw n x)).trans (by rw [← Finset.sum_mul, hs, one_mul])
  linarith [le_of_tendsto' lim E, pow_pos hq d]
