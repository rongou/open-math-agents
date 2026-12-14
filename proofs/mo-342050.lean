import OMAStatements.S_mo_342050
import Mathlib
open CategoryTheory
private theorem obj_ext {D : Type*} [Category* D] {G : Comonad D} {X Y : G.Coalgebra}
    (h : X.A = Y.A) (k : HEq X.a Y.a) : X = Y := by
  cases X
  cases Y
  cases h
  cases k
  rfl
private theorem hom_ext {D : Type*} [Category* D] {G : Comonad D} {X Y X' Y' : G.Coalgebra}
    (hx : X = X') (hy : Y = Y') (f : X ⟶ Y) (g : X' ⟶ Y') (h : HEq f.f g.f) : HEq f g := by
  subst X'
  subst Y'
  exact heq_of_eq (Comonad.Coalgebra.Hom.ext (eq_of_heq h))
theorem OMA.solution : type_of% @OMA.S_mo_342050.main := by
  intro C _ T
  let K := Comonad.comparison T.adj
  have hk (X : C) : HEq (K.obj X).a (T.free.map (T.η.app X)) := by
    apply heq_of_eq
    change T.free.map (T.adj.unit.app X) = _
    congr 1
    exact Category.comp_id (T.η.app X)
  refine ⟨K, ⟨fun _ => rfl, hk, fun _ => HEq.rfl⟩, ?_⟩
  intro L h
  have ho : ∀ X, L.obj X = K.obj X := fun X => obj_ext (h.1 X) ((h.2.1 X).trans (hk X).symm)
  exact Functor.hext ho (fun X Y f => hom_ext (ho X) (ho Y) _ _ (h.2.2 f))
