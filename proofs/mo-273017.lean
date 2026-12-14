import OMAStatements.S_mo_273017
import Mathlib
open Real intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_273017.main := by
  constructor
  · intro C
    let H := |C|+1
    have hp : 0 < H := by dsimp [H]; positivity
    let c := 1+H
    let x := fun t => exp (c*t)
    refine ⟨fun u => H*u,x,H,hp, mul_zero _, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v
      rw [← mul_sub, abs_mul, abs_of_pos hp]
    · dsimp [x]; fun_prop
    · simp [x]
    · intro t ht
      constructor
      · apply one_le_exp; positivity
      · have hd (s : ℝ) : HasDerivAt x (c*x s) s := by
          simpa [x,mul_comm,mul_left_comm,mul_assoc] using (((hasDerivAt_id s).const_mul c).exp)
        have hc : Continuous x := by dsimp [x]; fun_prop
        have hf := integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => hd s) ((continuous_const.mul hc).intervalIntegrable _ _)
        rw [integral_const_mul] at hf ⊢
        linarith
    · have hh := add_one_le_exp c
      have hh' := le_abs_self (exp c-1)
      simp only [x,mul_zero,exp_zero,abs_one,mul_one]
      dsimp [c, H] at hh hh' ⊢
      linarith [le_abs_self C]
  · intro A B m U W hA hB hU hs hw
    have aux : ∀ n ≤ m, 1+U n ≤ (1+A+B)^n * (1+U 0) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro hn
        have hl : n < m := by omega
        have H := mul_le_mul_of_nonneg_left (ih hl.le) (by linarith : 0 ≤ 1+A+B)
        calc
          1+U (n+1) ≤ (1+A+B)*(1+U n) := by nlinarith [hs n hl, hw n hl, mul_nonneg hA (hU n)]
          _ ≤ _ := H.trans_eq (by rw [pow_succ]; ring)
    exact aux m le_rfl

