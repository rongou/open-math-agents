import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.Algebra.Squarefree.Basic

/-!
# Finite-order complex matrices are diagonalizable with unit-circle eigenvalues

Source: https://mathoverflow.net/questions/300954 (question body: the statement that a
continuous complex representation of a profinite Galois group takes only finitely many values
and each image matrix is diagonalizable with eigenvalues on the unit circle).

Conventions: for `n : ℕ` and `A : Matrix (Fin n) (Fin n) ℂ` of finite order (`A ^ m = 1` for
some `m : ℕ` with `0 < m`), we state:
1. every eigenvalue `μ : ℂ` of `A` (i.e. `∃ v : Fin n → ℂ, v ≠ 0 ∧ A.mulVec v = μ • v`)
   satisfies `μ ^ m = 1` and `‖μ‖ = 1`;
2. `minpoly ℂ A ∣ Polynomial.X ^ m - 1` and `Squarefree (minpoly ℂ A)`;
3. the linear endomorphism `A.toLin'` on `Fin n → ℂ` is diagonalizable:
   `⨆ μ : ℂ, A.toLin'.eigenspace μ = ⊤`.

Credit: @yhay81

Not stated here: the local Langlands correspondence and the main question asking for a
description of supercuspidal representations of `GL_n(F)` arising from representations of
`Gal(F̄/F)` rather than the Weil group `W`.
-/

namespace OMA.S_mo_300954

/-- Every finite-order complex `n × n` matrix (`A ^ m = 1`, `m > 0`) has all eigenvalues on
the unit circle (`μ ^ m = 1`, `‖μ‖ = 1`), has a squarefree minimal polynomial dividing
`X ^ m - 1`, and is diagonalizable over `ℂ` (`⨆ μ, A.toLin'.eigenspace μ = ⊤`). -/
theorem main :
    ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
      0 < m → A ^ m = 1 →
        (∀ (μ : ℂ) (v : Fin n → ℂ), v ≠ 0 → A.mulVec v = μ • v → μ ^ m = 1 ∧ ‖μ‖ = 1) ∧
        (minpoly ℂ A ∣ Polynomial.X ^ m - 1 ∧ Squarefree (minpoly ℂ A)) ∧
        (⨆ μ : ℂ, Module.End.eigenspace A.toLin' μ = ⊤) := by
  sorry

end OMA.S_mo_300954
