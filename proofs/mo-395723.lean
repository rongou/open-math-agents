import OMAStatements.S_mo_395723
import Mathlib

open OMA.S_mo_395723

theorem OMA.solution : type_of% @OMA.S_mo_395723.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun f => f (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ)) h
    simp [L, ev] at this
  · intro p
    simp [L, ev, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  · intro p
    simp [L, ev, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
