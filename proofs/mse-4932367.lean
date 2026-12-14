import OMAStatements.S_mse_4932367
import Mathlib

open OMA.S_mse_4932367

theorem OMA.solution : type_of% @OMA.S_mse_4932367.main := by
  intro n M c t
  induction t with
  | zero =>
      simp [run, lift]
  | succ t ih =>
      rcases ih with ⟨ih, his⟩
      simp only [run]
      rw [ih]
      cases h : (run M c t).state with
      | none =>
          simp [step, lift, h]
      | some q =>
          simp only [step, h]
          dsimp [extend]
          have hq : (Fin.castSucc q).val < n := by
            exact q.isLt
          simp_all [Rule, step, run, lift, extend]
