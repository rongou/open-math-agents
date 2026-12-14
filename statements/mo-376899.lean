import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

/-! # Comonad from an adjunction and the Godement/Bar cosimplicial coboundary
Source: https://mathoverflow.net/questions/376899
Credit: @yhay81

From the comonad cohomology (Bar/Godement cosimplicial construction) in
MO 376899:
1. Any adjunction `L ⊣ R` between categories `C` and `D` induces a comonad
   `G = adj.toComonad` on `D` with underlying endofunctor `R ⋙ L`.
2. For any comonad `G` on a preadditive category `D` and object `X : D`,
   defining the iterated objects `G^{n+1} X` (`iterObj G n X`) and the
   cosimplicial coface maps `coface G n i X : G^{n+1} X ⟶ G^{n+2} X`
   (`i : Fin (n + 1)`) by inserting `G.δ` at position `i`:
   - they satisfy the cosimplicial identities
     `coface G n i X ≫ coface G (n + 1) j.succ X = coface G n j X ≫ coface G (n + 1) i.castSucc X`
     for all `i ≤ j`;
   - the alternating coboundary
     `coboundary G n X = ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) • coface G n i X`
     satisfies `coboundary G n X ≫ coboundary G (n + 1) X = 0`.
-/
namespace OMA.S_mo_376899

open CategoryTheory

/-- Iterated application `G^{n+1}(X)` of a comonad `G` on `D`. -/
def iterObj {D : Type} [Category D] (G : Comonad D) : ℕ → D → D
  | 0, X => G.obj X
  | n + 1, X => G.obj (iterObj G n X)

/-- The `i`-th coface map `d^i : G^{n+1}(X) ⟶ G^{n+2}(X)` inserting `G.δ` at position `i`. -/
def coface {D : Type} [Category D] (G : Comonad D) :
    ∀ (n : ℕ) (_i : Fin (n + 1)) (X : D), iterObj G n X ⟶ iterObj G (n + 1) X
  | 0, _, X => G.δ.app X
  | n + 1, i, X =>
    Fin.cases (G.δ.app (iterObj G n X)) (fun k => G.map (coface G n k X)) i

/-- The alternating cosimplicial coboundary `∂^n : G^{n+1}(X) ⟶ G^{n+2}(X)`. -/
def coboundary {D : Type} [Category D] [Preadditive D] (G : Comonad D)
    (n : ℕ) (X : D) : iterObj G n X ⟶ iterObj G (n + 1) X :=
  ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) • coface G n i X

theorem main :
    (∀ (C D : Type) [Category C] [Category D] (L : C ⥤ D) (R : D ⥤ C) (adj : L ⊣ R),
      adj.toComonad.toFunctor = R ⋙ L) ∧
    (∀ (D : Type) [Category D] [Preadditive D] (G : Comonad D) (n : ℕ) (X : D),
      (∀ (i j : Fin (n + 1)), i ≤ j →
        coface G n i X ≫ coface G (n + 1) j.succ X =
          coface G n j X ≫ coface G (n + 1) i.castSucc X) ∧
      coboundary G n X ≫ coboundary G (n + 1) X = 0) := by
  sorry

end OMA.S_mo_376899
