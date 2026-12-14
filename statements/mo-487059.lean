import Mathlib.GroupTheory.OrderOfElement

/-!
# MathOverflow 487059: Group fingerprint

For finite groups, we study isomorphism invariants ("fingerprints") built from
element-order frequencies, commutativity, conjugacy-class size frequencies,
and square counts, together with the existence of a complete fingerprint on
finite groups given by Cayley tables.

1. Any group isomorphism preserves cardinality, commutativity, the element-order
   frequency function, the conjugacy-class size frequency function, and the
   number of distinct squares.
2. Element-order frequencies alone fail to separate non-isomorphic finite groups
   already at orders 16 and 27 (each realized by an abelian and a non-abelian
   group, hence separated by commutativity).
3. Even the combined fingerprint consisting of cardinality, commutativity,
   element-order frequencies, and conjugacy-class size frequencies fails to
   separate non-isomorphic non-abelian finite groups already at order 16 (well
   below 500), whereas the number of distinct squares distinguishes the two
   order-16 witnesses.
4. There exists a complete fingerprint mapping finite groups on `Fin k` to
   `List ℕ` that agrees on two groups if and only if they are isomorphic.
-/

namespace OMA.S_mo_487059

/-- A group `G` is abelian if all pairs of elements commute. -/
def isAbelian (G : Type*) [Group G] : Prop :=
  ∀ a b : G, a * b = b * a

/-- The number of elements of a finite group `G` having exact order `d`. -/
noncomputable def orderFreq (G : Type*) [Group G] [Fintype G] (d : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun g : G => orderOf g = d)).card

/-- The number of conjugacy classes of a finite group `G` having size `m`. -/
noncomputable def conjClassSizeFreq (G : Type*) [Group G] [Fintype G] (m : ℕ) : ℕ := by
  classical
  exact ((Finset.univ.image (fun g : G => Finset.univ.filter (fun h : G => IsConj g h))).filter
    (fun C => C.card = m)).card

/-- The number of distinct squares `g * g` in a finite group `G`. -/
noncomputable def squareCount (G : Type*) [Group G] [Fintype G] : ℕ := by
  classical
  exact (Finset.univ.image (fun g : G => g * g)).card

theorem main :
    (∀ {G H : Type} [Group G] [Fintype G] [Group H] [Fintype H],
      Nonempty (G ≃* H) →
      Fintype.card G = Fintype.card H ∧
      (isAbelian G ↔ isAbelian H) ∧
      orderFreq G = orderFreq H ∧
      conjClassSizeFreq G = conjClassSizeFreq H ∧
      squareCount G = squareCount H) ∧
    (∃ (G₁ H₁ : Type) (_ : Group G₁) (_ : Fintype G₁) (_ : Group H₁) (_ : Fintype H₁),
      Fintype.card G₁ = 16 ∧ Fintype.card H₁ = 16 ∧
      orderFreq G₁ = orderFreq H₁ ∧ isAbelian G₁ ∧ ¬ isAbelian H₁ ∧
      IsEmpty (G₁ ≃* H₁)) ∧
    (∃ (G₂ H₂ : Type) (_ : Group G₂) (_ : Fintype G₂) (_ : Group H₂) (_ : Fintype H₂),
      Fintype.card G₂ = 27 ∧ Fintype.card H₂ = 27 ∧
      orderFreq G₂ = orderFreq H₂ ∧ isAbelian G₂ ∧ ¬ isAbelian H₂ ∧
      IsEmpty (G₂ ≃* H₂)) ∧
    (∃ (G₃ H₃ : Type) (_ : Group G₃) (_ : Fintype G₃) (_ : Group H₃) (_ : Fintype H₃),
      Fintype.card G₃ = 16 ∧ Fintype.card H₃ = 16 ∧
      ¬ isAbelian G₃ ∧ ¬ isAbelian H₃ ∧
      orderFreq G₃ = orderFreq H₃ ∧
      conjClassSizeFreq G₃ = conjClassSizeFreq H₃ ∧
      squareCount G₃ ≠ squareCount H₃ ∧
      IsEmpty (G₃ ≃* H₃)) ∧
    (∃ f : ∀ (k : ℕ), Group (Fin k) → List ℕ,
      ∀ (k₁ k₂ : ℕ) (g₁ : Group (Fin k₁)) (g₂ : Group (Fin k₂)),
        f k₁ g₁ = f k₂ g₂ ↔
          Nonempty (@MulEquiv (Fin k₁) (Fin k₂) g₁.toMul g₂.toMul)) := by
  sorry

end OMA.S_mo_487059
