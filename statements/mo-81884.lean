import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Good reduction of isogenous abelian varieties over finite extensions
Source: https://mathoverflow.net/questions/81884
Credit: @yhay81

The question asks whether two abelian varieties `A` and `B` over a finitely
generated field `K` that become isogenous over a finite extension `L / K` must
have the same points of good reduction.
As pointed out in the comment, this already fails in dimension 1 (even over `ℚ`)
for quadratic twists of elliptic curves: `E₁ : y² = x³ - x` (`Δ = 64`) and its
quadratic twist `E₂ : y² = x³ - 25x` (`Δ = 64 · 5⁶`) become isomorphic over the
quadratic extension `ℚ(√5)`, `E₁` has good reduction at `p = 5` (`v₅(Δ) = 0`),
yet every `ℚ`-isomorphic Weierstrass model of `E₂` has `v₅(Δ) ≡ 6 (mod 12)`,
hence `v₅(Δ) ≠ 0` (bad reduction at `p = 5`).
We state the positive claim for elliptic curves over `ℚ` to be disproved.
-/
namespace OMA.S_mo_81884

theorem main :
    ∀ (E₁ E₂ : WeierstrassCurve ℚ),
      E₁.IsElliptic → E₂.IsElliptic →
      (∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (_ : FiniteDimensional ℚ L)
         (C : WeierstrassCurve.VariableChange L),
         C • E₁.baseChange L = E₂.baseChange L) →
      ∀ (p : ℕ), p.Prime →
        (∃ C₁ : WeierstrassCurve.VariableChange ℚ, padicValRat p (C₁ • E₁).Δ = 0) →
        (∃ C₂ : WeierstrassCurve.VariableChange ℚ, padicValRat p (C₂ • E₂).Δ = 0) := by
  sorry

end OMA.S_mo_81884
