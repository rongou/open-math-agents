import Mathlib

/-! # Interesting families of groups as group extensions
Source: https://mathoverflow.net/questions/143143

For a prime `p`, the family of nontrivial finite `p`-groups consists exactly
of the central extensions of finite `p`-groups by groups of order `p`.
The normal subgroup and quotient specify the canonical short exact sequence. -/

namespace OMA.S_mo_143143

open scoped QuotientGroup

theorem main : ∀ (p : ℕ) (_ : Nat.Prime p) (G : Type*) [Group G],
    (Finite G ∧ Nontrivial G ∧ IsPGroup p G) ↔ ∃ (K : Subgroup G) (_ : K.Normal),
      K ≤ Subgroup.center G ∧ Nat.card K = p ∧ Finite (G ⧸ K) ∧ IsPGroup p (G ⧸ K) := by
  sorry

end OMA.S_mo_143143
