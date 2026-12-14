import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Norm-form discriminant for binary quadratic forms (`n = 2`)

Source: https://mathoverflow.net/questions/289321 (question body remark that for `n = 2`,
the norm-form discriminant `Δ(F) = (a_F * det M_F)^n` agrees with the usual discriminant of
binary quadratic forms).
Credit: @yhay81

For a binary quadratic form factored over a commutative ring `R` as
`F(x, y) = a_F * (x + α₁ * y) * (x + α₂ * y) = a * x^2 + b * x * y + c * y^2`
(with `a = a_F`, `b = a_F * (α₁ + α₂)`, `c = a_F * α₁ * α₂`), let
`M_F = ![![1, α₁], ![1, α₂]]` be the `2 × 2` matrix of linear-form coefficients and
`Δ(F) = (a_F * det M_F)^2`. We state that:
1. `Δ(F) = b^2 - 4 * a * c`, agreeing with the classical binary quadratic discriminant;
2. `Δ(F)` is invariant under swapping `α₁` and `α₂`, and under right-multiplication of `M_F`
   by any `2 × 2` matrix `g` with `det g = 1`.

Not stated here: the higher-degree (`n > 2`) correspondence between ideal classes and norm
forms (the question's open inquiry).
-/

namespace OMA.S_mo_289321

/-- The `2 × 2` linear-form coefficient matrix `M_F = [[1, α₁], [1, α₂]]`. -/
def coeffMatrix {R : Type*} [One R] (α₁ α₂ : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, α₁; 1, α₂]

/-- The `n = 2` norm-form discriminant `Δ(F) = (a_F * det M_F)^2`. -/
def normFormDisc {R : Type*} [CommRing R] (a_F α₁ α₂ : R) : R :=
  (a_F * (coeffMatrix α₁ α₂).det) ^ 2

theorem main :
    ∀ (R : Type) [CommRing R] (a_F α₁ α₂ : R),
      normFormDisc a_F α₁ α₂ =
        (a_F * (α₁ + α₂)) ^ 2 - 4 * a_F * (a_F * α₁ * α₂) ∧
      normFormDisc a_F α₁ α₂ = normFormDisc a_F α₂ α₁ ∧
      (∀ g : Matrix (Fin 2) (Fin 2) R, g.det = 1 →
        (a_F * (coeffMatrix α₁ α₂ * g).det) ^ 2 = normFormDisc a_F α₁ α₂) := by
  sorry

end OMA.S_mo_289321
