import Mathlib.Order.CompleteLattice.Basic

/-!
# Fixed Points of an Interior Operator on a Complete Lattice

Source: https://mathoverflow.net/questions/66593 (question body and comment 2).
In discussing a meet-preserving interior operator extracting feasible codes in a Heyting
algebra, comment 2 notes that the fixed points of such an interior operator form a lattice.
More generally, for any interior operator `I : α → α` (`I x ≤ x`, monotone, idempotent) on a
complete lattice `α`:
1. The set of fixed points `{x : α | I x = x}` equals `Set.range I`.
2. `{x : α | I x = x}` is closed under arbitrary suprema (`sSup`).
3. If `I` preserves binary meets (`I (x ⊓ y) = I x ⊓ I y`), then `{x : α | I x = x}` is closed
   under both binary joins (`⊔`) and binary meets (`⊓`).

Conventions: `α` is a `CompleteLattice`, and an interior operator is a function `I : α → α`
satisfying `∀ x, I x ≤ x`, `Monotone I`, and `∀ x, I (I x) = I x`.

Credit: @yhay81

Not stated here: polytime realizability and subuniverses of Hyland's effective topos.
-/

namespace OMA.S_mo_66593

/-- For an interior operator `I` on a complete lattice `α`, its fixed points equal
`Set.range I`, are closed under arbitrary suprema, and (if `I` preserves `⊓`) are closed
under binary joins and binary meets. -/
theorem main :
    ∀ (α : Type*) [CompleteLattice α] (I : α → α),
      (∀ x, I x ≤ x) → Monotone I → (∀ x, I (I x) = I x) →
        {x : α | I x = x} = Set.range I ∧
        (∀ S : Set α, S ⊆ {x : α | I x = x} → sSup S ∈ {x : α | I x = x}) ∧
        ((∀ x y, I (x ⊓ y) = I x ⊓ I y) →
          ∀ x y, I x = x → I y = y → I (x ⊔ y) = x ⊔ y ∧ I (x ⊓ y) = x ⊓ y) := by
  sorry

end OMA.S_mo_66593
