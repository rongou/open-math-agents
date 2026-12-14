import Mathlib.Algebra.Lie.Basic
import Mathlib.Data.Finsupp.Basic

/-!
# X with H*(X) = affine Verma module?

Source: https://mathoverflow.net/questions/349251 (question body, first paragraph: the central
extension of the loop algebra using an invariant bilinear form `κ` on a Lie algebra `g`).
Credit: @yhay81

For a commutative ring `k`, a `k`-Lie algebra `L`, and a symmetric `L`-invariant bilinear form
`κ : L →ₗ[k] L →ₗ[k] k` (meaning `κ x y = κ y x` and `κ ⁅z, x⁆ y + κ x ⁅z, y⁆ = 0`), the
Laurent loop Lie algebra `ℤ →₀ L` has bracket `loopBracket` given on generators by
`⁅single m x, single n y⁆ = single (m + n) ⁅x, y⁆` and affine 2-cocycle `loopCocycle κ` given
on generators by `ω(single m x, single n y) = m * κ x y` if `m + n = 0` and `0` otherwise. We
state that `loopCocycle κ` is alternating (`loopCocycle κ u u = 0`) and satisfies the Lie
2-cocycle identity
`loopCocycle κ (loopBracket u v) w + loopCocycle κ (loopBracket v w) u + loopCocycle κ (loopBracket w u) v = 0`,
which ensures that the central extension `(ℤ →₀ L) ⊕ k` is a Lie algebra.

Not stated here: the affine Verma module `V_κ(g)` and the main question asking for a space or
stack `X` whose cohomology is `V_κ(g)`.
-/

namespace OMA.S_mo_349251

/-- The Lie bracket on the Laurent loop algebra `ℤ →₀ L`. -/
noncomputable def loopBracket {L : Type} [LieRing L] (u v : ℤ →₀ L) : ℤ →₀ L :=
  u.sum fun m x => v.sum fun n y => Finsupp.single (m + n) ⁅x, y⁆

/-- The affine Kac-Moody 2-cocycle on `ℤ →₀ L` associated to a bilinear form `κ` on `L`. -/
noncomputable def loopCocycle {k L : Type} [CommRing k] [LieRing L] [Module k L]
    (κ : L →ₗ[k] L →ₗ[k] k) (u v : ℤ →₀ L) : k :=
  u.sum fun m x => v.sum fun n y => if m + n = 0 then (m : k) * κ x y else 0

theorem main :
    ∀ (k L : Type) [CommRing k] [LieRing L] [LieAlgebra k L]
      (κ : L →ₗ[k] L →ₗ[k] k),
      (∀ x y : L, κ x y = κ y x) →
      (∀ x y z : L, κ ⁅z, x⁆ y + κ x ⁅z, y⁆ = 0) →
      (∀ u : ℤ →₀ L, loopCocycle κ u u = 0) ∧
      (∀ u v w : ℤ →₀ L,
        loopCocycle κ (loopBracket u v) w +
        loopCocycle κ (loopBracket v w) u +
        loopCocycle κ (loopBracket w u) v = 0) := by
  sorry

end OMA.S_mo_349251
