import Mathlib

/-! # Relationship of additive and triangulated structures in a triangulated category
Source: https://mathoverflow.net/questions/127980

The cone of `(f,g)` is a common vertex of three octahedral triangles relating it
 to the cones of `f`, `g`, and `f+g`. The third vertices are all `Y[1]`. The
connecting maps are given by the shifted kernel inclusions of the two projections
and the codiagonal, with the sign from rotation.
-/
namespace OMA.S_mo_127980
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
universe u v
 theorem main :
 ∀ (T : Type u) [Category.{v} T] [Preadditive T] [HasZeroObject T]
 [HasBinaryBiproducts T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
 [Pretriangulated T] [IsTriangulated T]
 (X Y : T) (f g : X ⟶ Y)
 (C : Fin 3 → T) (v : ∀ i, Y ⟶ C i)
 (w : ∀ i, C i ⟶ (shiftFunctor T 1).obj X),
 (∀ i, Triangle.mk (C := T) (![f, g, f + g] i) (v i) (w i) ∈ distinguishedTriangles (C := T)) →
 ∃ (D : T) (a : (Y ⊞ Y) ⟶ D) (b : D ⟶ (shiftFunctor T 1).obj X),
 Triangle.mk (biprod.lift f g) a b ∈ distinguishedTriangles (C := T) ∧
 ∀ i : Fin 3, ∃ (u : D ⟶ C i) (z : C i ⟶ (shiftFunctor T 1).obj Y),
 let p : (Y ⊞ Y) ⟶ Y := ![biprod.fst, biprod.snd, biprod.desc (𝟙 Y) (𝟙 Y)] i
 let k : Y ⟶ (Y ⊞ Y) := ![biprod.inr, biprod.inl, biprod.lift (𝟙 Y) (-𝟙 Y)] i
 let t := -(shiftFunctor T 1).map k
 Triangle.mk u z (t ≫ (shiftFunctor T 1).map a) ∈ distinguishedTriangles (C := T) ∧
 a ≫ u = p ≫ v i ∧ u ≫ w i = b ∧ v i ≫ z = 0 ∧
 w i ≫ (shiftFunctor T 1).map (biprod.lift f g) = z ≫ t := by sorry
end OMA.S_mo_127980
