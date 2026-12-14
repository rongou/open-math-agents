import OMAStatements.S_mo_405292
import Mathlib

open MvPolynomial

noncomputable def opus54_shear (p : ℕ) [Fact p.Prime] (k : ℕ) :
    MvPolynomial (Fin 2) (ZMod p) ≃ₐ[ZMod p] MvPolynomial (Fin 2) (ZMod p) :=
  AlgEquiv.ofAlgHom
    (aeval ![X 0 + X 1 ^ k, X 1])
    (aeval ![X 0 - X 1 ^ k, X 1])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp)

theorem OMA.solution : type_of% @OMA.S_mo_405292.main := by
  intro p _
  apply Infinite.of_injective (opus54_shear p)
  intro k l h
  have h0 := congrArg (fun e => e (X 0)) h
  simp only [opus54_shear, AlgEquiv.ofAlgHom_apply, aeval_X, Matrix.cons_val_zero] at h0
  have h1 : (X 1 : MvPolynomial (Fin 2) (ZMod p)) ^ k = X 1 ^ l := add_left_cancel h0
  have h2 := congrArg MvPolynomial.totalDegree h1
  simpa [MvPolynomial.totalDegree_X_pow] using h2
