import Mathlib.Algebra.Lie.Basic

/-!
# λ-rescaled Lie bracket and its isomorphism for invertible λ

Source: https://mathoverflow.net/questions/160141 (comment 1: the remark describing
λ-deformed nilpotent thickenings in terms of a λ-rescaled Lie bracket, degenerating the
Lie bracket at `λ = 1` to the abelian bracket at `λ = 0`).

Conventions: for a commutative ring `R`, a Lie algebra `L` over `R` (`LieRing L`,
`LieAlgebra R L`), and a scalar `c : R`, we define `rescaledBracket c x y = c • ⁅x, y⁆`.
We state that:
1. `rescaledBracket c` is `R`-bilinear, alternating (`rescaledBracket c x x = 0`), and
   satisfies the Jacobi identity;
2. for every unit `u : Rˣ`, there is an `R`-linear equivalence `f : L ≃ₗ[R] L` satisfying
   `f ⁅x, y⁆ = rescaledBracket (u : R) (f x) (f y)` for all `x, y : L` (namely scaling by `u⁻¹`).

Credit: @yhay81

Not stated here: the main question asking for an algebraic description of a degeneration of
the crystalline site on a smooth complex variety `X`.
-/

namespace OMA.S_mo_160141

/-- The `c`-rescaled Lie bracket `[x, y]_c = c • ⁅x, y⁆`. -/
def rescaledBracket {R L : Type} [CommRing R] [LieRing L] [Module R L] (c : R) (x y : L) : L :=
  c • ⁅x, y⁆

/-- For any commutative ring `R`, Lie algebra `L` over `R`, and scalar `c : R`,
`rescaledBracket c` satisfies the Lie algebra axioms over `R`, and for every unit `u : Rˣ`,
`(L, ⁅·, ·⁆)` is isomorphic to `(L, rescaledBracket u)` via an `R`-linear equivalence. -/
theorem main :
    ∀ (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L],
      (∀ (c : R),
        (∀ x y z : L, rescaledBracket c (x + y) z = rescaledBracket c x z + rescaledBracket c y z) ∧
        (∀ x y z : L, rescaledBracket c x (y + z) = rescaledBracket c x y + rescaledBracket c x z) ∧
        (∀ (r : R) (x y : L), rescaledBracket c (r • x) y = r • rescaledBracket c x y) ∧
        (∀ (r : R) (x y : L), rescaledBracket c x (r • y) = r • rescaledBracket c x y) ∧
        (∀ x : L, rescaledBracket c x x = 0) ∧
        (∀ x y z : L,
          rescaledBracket c x (rescaledBracket c y z) +
          rescaledBracket c y (rescaledBracket c z x) +
          rescaledBracket c z (rescaledBracket c x y) = 0)) ∧
      (∀ u : Rˣ, ∃ f : L ≃ₗ[R] L,
        ∀ x y : L, f ⁅x, y⁆ = rescaledBracket (u : R) (f x) (f y)) := by
  sorry

end OMA.S_mo_160141
