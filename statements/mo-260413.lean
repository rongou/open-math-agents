import Mathlib
/-! # F symbols for finite groups
https://mathoverflow.net/questions/260413

Index individual copies in the irreducible splitting of each pair product.
The projector onto each right channel extracts the corresponding block of F.
-/
namespace OMA.S_mo_260413
open CategoryTheory MonoidalCategory
open scoped BigOperators
structure Splitting {G : Type} [Group G] (X : Rep ℂ G) (I : Type) [Fintype I] where
  obj : I → Rep ℂ G
  simple : ∀ i, Simple (obj i)
  inc : ∀ i, obj i ⟶ X
  proj : ∀ i, X ⟶ obj i
  diag : ∀ i, inc i ≫ proj i = 𝟙 _
  offDiag : ∀ i j, i ≠ j → inc i ≫ proj j = 0
  total : ∑ i, proj i ≫ inc i = 𝟙 X

theorem main : ∀ (G : Type) [Group G] [Fintype G] (A B C D : Rep ℂ G)
    [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] [FiniteDimensional ℂ C]
    [FiniteDimensional ℂ D] [Simple D] (I J : Type) [Fintype I] [Fintype J]
    (L : Splitting (A ⊗ B) I) (R : Splitting (B ⊗ C) J)
    (K : I → Type) (N : J → Type) [∀ i, Fintype (K i)] [∀ j, Fintype (N j)]
    (l : ∀ i, Module.Basis (K i) ℂ (D ⟶ L.obj i ⊗ C))
    (r : ∀ j, Module.Basis (N j) ℂ (D ⟶ A ⊗ R.obj j)),
    ∃! F : Matrix (Σ j, N j) (Σ i, K i) ℂ, ∀ i k,
      ∑ j, ∑ n, F ⟨j,n⟩ ⟨i,k⟩ • (r j n ≫ (A ◁ R.inc j)) =
        l i k ≫ (L.inc i ▷ C) ≫ (α_ A B C).hom := by sorry
end OMA.S_mo_260413
