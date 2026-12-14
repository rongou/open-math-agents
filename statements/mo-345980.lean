import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Action.Defs

/-!
# Balanced product G ×_P Y and its left G-action

Source: https://mathoverflow.net/questions/345980 (fourth comment on the question).

The question asks for the precise definition of the balanced (contracted) product `G ×_P Y`
appearing in Kirwan's book for a reductive group `G`, a parabolic subgroup `P ≤ G`, and a
`P`-invariant subvariety `Y`, and why it is smooth. The fourth comment gives the definition
`G ×_P Y = (G × Y) / ~` where `(g * p, y) ~ (g, p • y)` for all `p ∈ P`.

We formalize this set-theoretic construction for any group `G`, subgroup `P : Subgroup G`, and
left `P`-set `Y` (`MulAction P Y`): the relation `balancedRel G P Y (g₁, y₁) (g₂, y₂)` given by
`∃ p : P, g₁ * (p : G) = g₂ ∧ y₁ = p • y₂` is an equivalence relation on `G × Y`, and left
multiplication on the first factor descends to a well-defined left `G`-action on the quotient
`Quotient (Setoid.mk (balancedRel G P Y) hR)`.

Conventions: `P` is a `Subgroup G`, `Y` carries `MulAction P Y`, and the quotient is
`Quotient (Setoid.mk (balancedRel G P Y) hR)`.

Credit: @yhay81

Not stated here: algebraic variety structure, `P`-torsor structure, and smoothness of `G ×_P Y`.
-/

namespace OMA.S_mo_345980

/-- The equivalence relation `(g, p • y) ~ (g * p, y)` on `G × Y` defining the balanced product
`G ×_P Y`. -/
def balancedRel (G : Type) [Group G] (P : Subgroup G) (Y : Type) [MulAction P Y] :
    G × Y → G × Y → Prop
  | (g₁, y₁), (g₂, y₂) => ∃ p : P, g₁ * (p : G) = g₂ ∧ y₁ = p • y₂

theorem main :
    ∀ (G : Type) [Group G] (P : Subgroup G) (Y : Type) [MulAction P Y],
      ∃ hR : Equivalence (balancedRel G P Y),
        ∃ act : G → Quotient (Setoid.mk (balancedRel G P Y) hR) →
            Quotient (Setoid.mk (balancedRel G P Y) hR),
          (∀ g g' y,
            act g (Quotient.mk (Setoid.mk (balancedRel G P Y) hR) (g', y)) =
              Quotient.mk (Setoid.mk (balancedRel G P Y) hR) (g * g', y)) ∧
          (∀ q, act 1 q = q) ∧
          (∀ g₁ g₂ q, act (g₁ * g₂) q = act g₁ (act g₂ q)) := by
  sorry

end OMA.S_mo_345980
