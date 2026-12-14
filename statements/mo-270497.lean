import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Exponent and order of finite abelian and cyclic groups

Source: https://mathoverflow.net/questions/270497 (comment on the question by the asker)

In a comment on the question, the asker notes that for a finite cyclic group `Γ`, knowing
its order determines its exponent because the order equals the exponent.

We formalize two related facts:
1. For any finite group `G`, `Monoid.exponent G ∣ Fintype.card G`.
2. For any finite abelian group `G`, `G` is cyclic if and only if
   `Monoid.exponent G = Fintype.card G`.

Conventions: `Monoid.exponent G` is the exponent of `G`, `Fintype.card G` is its order,
and `IsCyclic G` is Mathlib's cyclic group predicate.

Credit: @yhay81

Not stated: cyclotomic `ℤ_p`-extensions, the `p`-adic regulator of a totally real number
field, Leopoldt's conjecture, and Gras's formula for the order of `Γ`.
-/

namespace OMA.S_mo_270497

theorem main :
    (∀ (G : Type) [Group G] [Fintype G], Monoid.exponent G ∣ Fintype.card G) ∧
    (∀ (G : Type) [CommGroup G] [Fintype G],
      IsCyclic G ↔ Monoid.exponent G = Fintype.card G) := by
  sorry

end OMA.S_mo_270497
