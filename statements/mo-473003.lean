import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# One-parameter subgroups of SL(2, ℝ) and the sl(2, ℝ) commutator relations

Source: https://mathoverflow.net/questions/473003 (question body: the three one-parameter
families `A(t)`, `B(t)`, `K(θ)` in `SL(2, ℝ)` and their associated generators in `sl(2, ℝ)`).

Conventions: we work with `2 × 2` real matrices `Matrix (Fin 2) (Fin 2) ℝ`. We define
`matA t = !![Real.exp t, 0; 0, Real.exp (-t)]`,
`matB t = !![Real.cosh t, Real.sinh t; Real.sinh t, Real.cosh t]`,
`matK θ = !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]`,
and their tangent matrices at `0`, `genA = !![1, 0; 0, -1]`, `genB = !![0, 1; 1, 0]`,
`genK = !![0, 1; -1, 0]`. We state that each family has determinant `1` and satisfies the
one-parameter subgroup law `M (s + t) = M s * M t`, and that the generators satisfy the
`sl(2, ℝ)` commutator relations `[genA, genB] = 2 • genK`, `[genB, genK] = (-2) • genA`,
and `[genK, genA] = (-2) • genB`.

Credit: @yhay81

Not stated here: the differential equation involving the Casimir operator `Ω_G` and the
Laplace-Beltrami operator on `SL(2, ℝ)`.
-/

namespace OMA.S_mo_473003

/-- The diagonal hyperbolic one-parameter subgroup `A(t)` of `SL(2, ℝ)`. -/
noncomputable def matA (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.exp t, 0; 0, Real.exp (-t)]

/-- The symmetric hyperbolic one-parameter subgroup `B(t)` of `SL(2, ℝ)`. -/
noncomputable def matB (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cosh t, Real.sinh t; Real.sinh t, Real.cosh t]

/-- The rotation one-parameter subgroup `K(θ)` of `SL(2, ℝ)`. -/
noncomputable def matK (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]

/-- Generator `X_A = A'(0)` in `sl(2, ℝ)`. -/
def genA : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- Generator `X_B = B'(0)` in `sl(2, ℝ)`. -/
def genB : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- Generator `X_K = K'(0)` in `sl(2, ℝ)`. -/
def genK : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- `matA`, `matB`, `matK` are one-parameter subgroups of `SL(2, ℝ)` and their generators
satisfy the `sl(2, ℝ)` Lie bracket relations. -/
theorem main :
    (∀ t : ℝ, (matA t).det = 1 ∧ (matB t).det = 1 ∧ (matK t).det = 1) ∧
    (∀ s t : ℝ,
      matA (s + t) = matA s * matA t ∧
      matB (s + t) = matB s * matB t ∧
      matK (s + t) = matK s * matK t) ∧
    (genA * genB - genB * genA = (2 : ℝ) • genK ∧
      genB * genK - genK * genB = (-2 : ℝ) • genA ∧
      genK * genA - genA * genK = (-2 : ℝ) • genB) := by
  sorry

end OMA.S_mo_473003
