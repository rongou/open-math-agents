import Mathlib

/-!
# a p-group with special property on one maximal abelian subgroup

Source: https://mathoverflow.net/questions/267090
Credit: @marcusbuffett

A sufficient criterion is that the quotient of a proper maximal abelian
subgroup by the center has prime order. Every element of its normalizer
outside the subgroup then centralizes precisely the center within that
subgroup. Finite p-groups supply such a normalizing element.
-/

namespace OMA.S_mo_267090

open Subgroup

theorem main :
    ∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime], IsPGroup p G →
      ∀ A : Subgroup G, A ≠ ⊤ → centralizer (A : Set G) = A →
        Nat.Prime (Nat.card (A ⧸ (center G).subgroupOf A)) →
        (∃ x : G, x ∈ normalizer A ∧ x ∉ A) ∧
        ∀ x : G, x ∉ A → ∀ a : G, a ∈ A →
          (Commute a x ↔ a ∈ center G) := by
  sorry

end OMA.S_mo_267090
