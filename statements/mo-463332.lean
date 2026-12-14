import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Explicit centralizer of the Kostant section matrix in `sl₂`

Source: https://mathoverflow.net/questions/463332 (question body, centralizer `G_u` of the
Kostant section element `[[0, u], [1, 0]]` in `sl₂`).
Credit: @yhay81

For a commutative ring `k` and `u : k`, let `X_u = ![![0, u], ![1, 0]]` be the Kostant
section element in `M₂(k)`. We prove:
1. A matrix `g : Matrix (Fin 2) (Fin 2) k` commutes with `X_u` iff `g = ![![a, b * u], ![b, a]]`
   for some `a, b : k`.
2. Any two matrices commuting with `X_u` commute with each other, and
   `det ![![a, b * u], ![b, a]] = a ^ 2 - b ^ 2 * u`.
3. When `u = v ^ 2` with `IsUnit (2 * v)`, the map
   `g ↦ (g 0 0 + g 1 0 * v, g 0 0 - g 1 0 * v)` is a multiplicative bijection from the
   centralizer `{g | g * X_u = X_u * g}` onto `k × k`, taking invertible matrices (`IsUnit g.det`)
   precisely to pairs of units `IsUnit x ∧ IsUnit y`.

Not stated here: the moduli space interpretation of the universal centralizer of `PGL₂(ℂ)`
as flat connections on Lagrangians in the cotangent bundle of `G^∨`.
-/

namespace OMA.S_mo_463332

/-- The Kostant section matrix `[[0, u], [1, 0]]`. -/
def kostant {k : Type} [CommRing k] (u : k) : Matrix (Fin 2) (Fin 2) k :=
  !![0, u; 1, 0]

/-- The parametrized centralizer matrix `[[a, b * u], [b, a]]`. -/
def centMat {k : Type} [CommRing k] (u a b : k) : Matrix (Fin 2) (Fin 2) k :=
  !![a, b * u; b, a]

theorem main :
    ∀ (k : Type) [CommRing k] (u : k),
      (∀ g : Matrix (Fin 2) (Fin 2) k,
        g * kostant u = kostant u * g ↔ ∃ a b : k, g = centMat u a b) ∧
      (∀ g₁ g₂ : Matrix (Fin 2) (Fin 2) k,
        g₁ * kostant u = kostant u * g₁ →
        g₂ * kostant u = kostant u * g₂ →
        g₁ * g₂ = g₂ * g₁) ∧
      (∀ a b : k, (centMat u a b).det = a ^ 2 - b ^ 2 * u) ∧
      (∀ v : k, u = v ^ 2 → IsUnit (2 * v) →
        let S := {g : Matrix (Fin 2) (Fin 2) k // g * kostant u = kostant u * g}
        let φ : S → k × k := fun g => (g.1 0 0 + g.1 1 0 * v, g.1 0 0 - g.1 1 0 * v)
        Function.Bijective φ ∧
        (∀ g₁ g₂ : S,
          φ ⟨g₁.1 * g₂.1, by
            rw [Matrix.mul_assoc, g₂.2, ← Matrix.mul_assoc, g₁.2, Matrix.mul_assoc]⟩ =
          ((φ g₁).1 * (φ g₂).1, (φ g₁).2 * (φ g₂).2)) ∧
        (∀ g : S, IsUnit g.1.det ↔ IsUnit (φ g).1 ∧ IsUnit (φ g).2)) := by
  sorry

end OMA.S_mo_463332
