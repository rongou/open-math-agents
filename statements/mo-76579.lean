import Mathlib
/-! # Maps between forcing posets
https://mathoverflow.net/questions/76579

In the regular-open locale presentation, a forcing projection induces a locale map:
inverse image takes regular opens to regular opens and preserves the frame operations.
-/
namespace OMA.S_mo_76579
def dn {P : Type*} [PartialOrder P] (U : Set P) : Set P :=
  {p | ∀ q ≤ p, ∃ r ≤ q, r ∈ U}
def Regular {P : Type*} [PartialOrder P] (U : Set P) : Prop := dn U = U

theorem main : ∀ {P Q : Type*} [PartialOrder P] [PartialOrder Q] (f : P →o Q),
    (∀ p q, q ≤ f p → ∃ r ≤ p, f r ≤ q) →
    (∀ U : Set Q, Regular U → Regular (f ⁻¹' U)) ∧
    (f ⁻¹' (Set.univ : Set Q) = Set.univ) ∧
    (∀ U V : Set Q, f ⁻¹' (U ∩ V) = f ⁻¹' U ∩ f ⁻¹' V) ∧
    (∀ S : Set (Set Q), (∀ U ∈ S, Regular U) →
      f ⁻¹' dn (⋃₀ S) = dn (⋃₀ ((fun U : Set Q => f ⁻¹' U) '' S))) := by sorry
end OMA.S_mo_76579
