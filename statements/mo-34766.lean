import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Prod

/-!
# Multiplication and inversion are group homomorphisms if and only if the group is abelian

Source: https://mathoverflow.net/questions/34766 (comment on the question by
Chris Schommer-Pries)

A comment on the question points out that when a group `G = A` is abelian, group
multiplication gives a group homomorphism `A × A → A` (inducing a topological group
structure `BA × BA → BA` on the classifying space), whereas this fails for non-abelian
groups.

We formalize the group-theoretic equivalence: for any group `G`, the following three
conditions are equivalent:
1. `G` is abelian (`∀ x y : G, x * y = y * x`).
2. Multiplication `(fun p : G × G => p.1 * p.2)` is a group homomorphism `G × G →* G`.
3. Inversion `(fun x : G => x⁻¹)` is a group homomorphism `G →* G`.

Conventions: `→*` is `MonoidHom`, and `G × G` has the product group structure.

Credit: @yhay81

Not stated: classifying spaces `BG`, H-spaces, mapping class groups of surfaces, Dehn
twists, and BV-operators in string topology.
-/

namespace OMA.S_mo_34766

theorem main :
    ∀ (G : Type) [Group G],
      ((∀ x y : G, x * y = y * x) ↔
        ∃ m : G × G →* G, ∀ p : G × G, m p = p.1 * p.2) ∧
      ((∀ x y : G, x * y = y * x) ↔
        ∃ i : G →* G, ∀ x : G, i x = x⁻¹) := by
  sorry

end OMA.S_mo_34766
