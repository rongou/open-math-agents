import OMAStatements.S_mo_319968
import Mathlib

namespace OMA.P319968

lemma A_zero (n : ℕ) : OMA.S_mo_319968.A 0 n = n + 1 := rfl

lemma A_succ (m n : ℕ) :
    OMA.S_mo_319968.A (m + 1) n = (OMA.S_mo_319968.F m)^[n + 1] 1 := rfl

lemma A_succ_zero (m : ℕ) : OMA.S_mo_319968.A (m + 1) 0 = OMA.S_mo_319968.A m 1 := by
  rw [A_succ]; rfl

lemma A_succ_succ (m n : ℕ) : OMA.S_mo_319968.A (m + 1) (n + 1) =
    OMA.S_mo_319968.A m (OMA.S_mo_319968.A (m + 1) n) := by
  rw [A_succ, A_succ, Function.iterate_succ_apply']; rfl

lemma A_eq : OMA.S_mo_319968.A = ack := by
  funext m n
  induction m generalizing n with
  | zero => rw [A_zero, ack_zero]
  | succ m ih =>
    induction n with
    | zero => rw [A_succ_zero, ack_succ_zero, ih]
    | succ n ihn => rw [A_succ_succ, ack_succ_succ, ihn, ih]

end OMA.P319968

theorem OMA.solution : type_of% @OMA.S_mo_319968.main := by
  refine ⟨OMA.P319968.A_zero, OMA.P319968.A_succ_zero, OMA.P319968.A_succ_succ, ?_, ?_⟩
  · rw [OMA.P319968.A_eq]; exact not_primrec₂_ack
  · rw [OMA.P319968.A_eq]; exact not_nat_primrec_ack_self
