import Mathlib

namespace OMA.S_mo_137375

def IsIrredComp {U : Type} [TopologicalSpace U] (C Z : Set U) : Prop :=
  IsIrreducible C ∧ C ⊆ Z ∧ ∀ S : Set U, IsIrreducible S → C ⊆ S → S ⊆ Z → S = C

def IsGammaClosed {U Γ : Type} [TopologicalSpace U] [SMul Γ U] (Z : Set U) : Prop :=
  IsClosed Z ∧ ∀ C : Set U, IsIrredComp C Z →
    ∃ A : Set U, IsClosed A ∧ (∀ g : Γ, (fun x => g • x) '' A = A) ∧ IsIrredComp C A

/-- For any topological space `U` with a continuous action of a finite group `Γ`,
the `Γ`-closed subsets of `U` (closed subsets whose irreducible components are
irreducible components of `Γ`-invariant closed subsets) form the closed sets of a topology. -/
theorem main :
    ∀ (U Γ : Type) [TopologicalSpace U] [Group Γ] [Finite Γ]
      [MulAction Γ U] [ContinuousConstSMul Γ U],
      IsGammaClosed (Γ := Γ) (∅ : Set U) ∧
      IsGammaClosed (Γ := Γ) (Set.univ : Set U) ∧
      (∀ Z₁ Z₂ : Set U, IsGammaClosed (Γ := Γ) Z₁ → IsGammaClosed (Γ := Γ) Z₂ →
        IsGammaClosed (Γ := Γ) (Z₁ ∪ Z₂)) ∧
      (∀ (ι : Type) (Z : ι → Set U), (∀ i, IsGammaClosed (Γ := Γ) (Z i)) →
        IsGammaClosed (Γ := Γ) (⋂ i, Z i)) := by
  sorry

end OMA.S_mo_137375
