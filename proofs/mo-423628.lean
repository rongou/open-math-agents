import OMAStatements.S_mo_423628
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Discrete.Basic

open CategoryTheory OMA.S_mo_423628

namespace OMA.Mo423628
open CategoryTheory.Adjunction

universe u v

private theorem limit_ext {I : Type u} [Category.{v} I] {C : AdjointDiagram I}
    {X Y : LimitCat C} {f g : X ⟶ Y} (h : ∀ i, f.app i = g.app i) : f = g := by
  cases f
  cases g
  congr
  exact funext h

private abbrev Index := Discrete Bool

private abbrev diagram : AdjointDiagram Index where
  C := fun _ => Bool
  catC := fun _ => inferInstance
  phi := fun _ => 𝟭 Bool
  psi := fun _ => 𝟭 Bool
  adj := fun _ => Adjunction.id
  psiId := fun _ => Iso.refl _
  psiComp := fun _ _ => (Functor.leftUnitor _).symm

private def constantTop : Bool ⥤ Bool where
  obj := fun _ => true
  map := fun _ => 𝟙 true

private def topMor : DiagramMor diagram diagram where
  F := fun _ => constantTop
  commPsi := fun _ => NatIso.ofComponents (fun _ => Iso.refl true) (fun _ => Subsingleton.elim _ _)
  commPsi_id := fun _ _ => Subsingleton.elim _ _
  commPsi_comp := fun _ _ _ => Subsingleton.elim _ _

private def topCompatible : CompatibleWithLeftAdjoints topMor where
  commPhi := fun _ => NatIso.ofComponents (fun _ => Iso.refl true) (fun _ => Subsingleton.elim _ _)
  mate_eq := fun _ _ => Subsingleton.elim _ _

private def insertVal (i : Index) (x : Bool) (j : Index) : Bool :=
  if j.as = i.as then x else false

private def insertObj (i : Index) (x : Bool) : LimitCat diagram where
  val := insertVal i x
  trans := fun {_j _k} a => eqToIso (congrArg (fun b => if b = i.as then x else false)
    (Discrete.eq_of_hom a).symm)
  trans_id := fun _ => Subsingleton.elim _ _
  trans_comp := fun _ _ => Subsingleton.elim _ _

private def insert (i : Index) : Bool ⥤ LimitCat diagram where
  obj := insertObj i
  map := fun {x y} f => {
    app := fun j => homOfLE (show insertVal i x j ≤ insertVal i y j by
      unfold insertVal
      split
      · exact leOfHom f
      · exact le_rfl)
    comm := fun _ => Subsingleton.elim _ _ }
  map_id := fun _ => by apply limit_ext; intro j; apply Subsingleton.elim
  map_comp := fun _ _ => by apply limit_ext; intro j; apply Subsingleton.elim

private def insertAdj (i : Index) : insert i ⊣ ev diagram i where
  unit := {
    app := fun x => homOfLE (show x ≤ insertVal i x i by simp [insertVal])
    naturality := fun _ _ _ => Subsingleton.elim _ _ }
  counit := {
    app := fun X => {
      app := fun j => homOfLE (show insertVal i (X.val i) j ≤ X.val j by
        unfold insertVal
        by_cases h : j.as = i.as
        · rw [if_pos h]
          have e : j = i := Discrete.ext h
          subst j
          exact le_rfl
        · rw [if_neg h]
          cases X.val j <;> decide)
      comm := fun _ => Subsingleton.elim _ _ }
    naturality := fun _ _ _ => by apply limit_ext; intro j; apply Subsingleton.elim }
  left_triangle_components := fun _ => by apply limit_ext; intro j; apply Subsingleton.elim
  right_triangle_components := fun _ => Subsingleton.elim _ _

private theorem topCounter :
    IsEmpty (insert (Discrete.mk false) ⋙ limitMap topMor ≅
      topMor.F (Discrete.mk false) ⋙ insert (Discrete.mk false)) := by
  refine ⟨fun e => ?_⟩
  have h : true ≤ false := leOfHom ((e.hom.app false).app (Discrete.mk true))
  exact (by decide : ¬ true ≤ false) h

section RightAdjoint

variable {I : Type u} [Category.{v} I] {C D : AdjointDiagram I}
variable (m : DiagramMor C D) (w : CompatibleWithLeftAdjoints m)
variable (G : ∀ i, D.C i ⥤ C.C i) (a : ∀ i, m.F i ⊣ G i)

private def rightSquare {i j : I} (α : i ⟶ j) : G j ⋙ C.psi α ≅ D.psi α ⋙ G i :=
  conjugateIsoEquiv ((C.adj α).comp (a j)) ((a i).comp (D.adj α))
    (w.commPhi α).symm

private theorem rightSquare_counit {i j : I} (α : i ⟶ j) (Y : D.C j) :
    (m.F i).map ((rightSquare m w G a α).hom.app Y) ≫ (a i).counit.app ((D.psi α).obj Y) =
      (m.commPsi α).hom.app ((G j).obj Y) ≫ (D.psi α).map ((a j).counit.app Y) := by
  have hp : (m.commPsi α).hom.app ((G j).obj Y) =
      (D.adj α).homEquiv _ _
        ((w.commPhi α).inv.app ((C.psi α).obj ((G j).obj Y)) ≫
          (m.F j).map ((C.adj α).counit.app ((G j).obj Y))) := by
    rw [w.mate_eq, Adjunction.homEquiv_unit, Functor.map_comp]
  have hc := conjugateEquiv_counit
    ((C.adj α).comp (a j)) ((a i).comp (D.adj α)) (w.commPhi α).inv Y
  simp only [Functor.comp_map, Adjunction.comp_counit_app] at hc
  change (D.phi α).map ((m.F i).map ((rightSquare m w G a α).hom.app Y)) ≫
    ((D.phi α).map ((a i).counit.app ((D.psi α).obj Y)) ≫ (D.adj α).counit.app Y) = _ at hc
  apply ((D.adj α).homEquiv _ Y).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  rw [hc, (D.adj α).counit_naturality]
  simp only [Functor.id_obj] at hp
  have hp' := congrArg (fun f => ((D.adj α).homEquiv _ _).symm f) hp
  simp only [Functor.comp_obj] at hp'
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit] at hp'
  simpa only [Category.assoc, Functor.comp_obj, Functor.id_obj] using
    congrArg (fun f => f ≫ (a j).counit.app Y) hp'.symm

private def rightTrans (Y : LimitCat D) {i j : I} (α : i ⟶ j) :
    (C.psi α).obj ((G j).obj (Y.val j)) ≅ (G i).obj (Y.val i) :=
  (rightSquare m w G a α).app (Y.val j) ≪≫ (G i).mapIso (Y.trans α)

private theorem rightTrans_counit (Y : LimitCat D) {i j : I} (α : i ⟶ j) :
    (m.F i).map ((rightTrans m w G a Y α).hom) ≫ (a i).counit.app (Y.val i) =
      (m.commPsi α).hom.app ((G j).obj (Y.val j)) ≫
        (D.psi α).map ((a j).counit.app (Y.val j)) ≫ (Y.trans α).hom := by
  change (m.F i).map ((rightSquare m w G a α).hom.app (Y.val j) ≫
    (G i).map (Y.trans α).hom) ≫ (a i).counit.app (Y.val i) = _
  rw [Functor.map_comp, Category.assoc]
  rw [(a i).counit_naturality (Y.trans α).hom, ← Category.assoc, rightSquare_counit,
    Category.assoc]

private def rightObj (Y : LimitCat D) : LimitCat C where
  val i := (G i).obj (Y.val i)
  trans := rightTrans m w G a Y
  trans_id i := by
    apply ((a i).homEquiv _ (Y.val i)).symm.injective
    simp only [Adjunction.homEquiv_counit, rightTrans_counit, Y.trans_id]
    have hn := (D.psiId i).hom.naturality ((a i).counit.app (Y.val i))
    simp only [Functor.id_map, Functor.id_obj, Functor.comp_obj] at hn
    rw [hn, ← Category.assoc, m.commPsi_id]
  trans_comp {i j k} α β := by
    apply ((a i).homEquiv _ (Y.val i)).symm.injective
    simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc, rightTrans_counit]
    have hn := (m.commPsi α).hom.naturality ((rightTrans m w G a Y β).hom)
    simp only [Functor.comp_map] at hn
    rw [← Category.assoc ((m.F i).map ((C.psi α).map _)), hn]
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, rightTrans_counit]
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% (m.commPsi_comp α β _)]
    have hc := (D.psiComp α β).hom.naturality_assoc ((a k).counit.app (Y.val k))
      ((D.psi α).map (Y.trans β).hom ≫ (Y.trans α).hom)
    simp only [Functor.comp_map, Functor.id_obj, Functor.comp_obj] at hc
    rw [← hc, Y.trans_comp]

private def rightFunctor : LimitCat D ⥤ LimitCat C where
  obj := rightObj m w G a
  map {X Y} f := {
    app := fun i => (G i).map (f.app i)
    comm := fun {i j} α => by
      change (C.psi α).map ((G j).map (f.app j)) ≫
        ((rightSquare m w G a α).hom.app (Y.val j) ≫ (G i).map (Y.trans α).hom) =
        ((rightSquare m w G a α).hom.app (X.val j) ≫ (G i).map (X.trans α).hom) ≫
          (G i).map (f.app i)
      have hn := (rightSquare m w G a α).hom.naturality (f.app j)
      simp only [Functor.comp_map, Functor.comp_obj] at hn
      rw [← Category.assoc, hn]
      simp only [Category.assoc, ← Functor.map_comp, f.comm α] }
  map_id X := limit_ext (fun i => (G i).map_id (X.val i))
  map_comp f g := limit_ext (fun i => (G i).map_comp (f.app i) (g.app i))

private theorem transpose_comm (X : LimitCat C) (Y : LimitCat D)
    (g : ∀ i, X.val i ⟶ (G i).obj (Y.val i)) {i j : I} (α : i ⟶ j) :
    let f := fun i => ((a i).homEquiv (X.val i) (Y.val i)).symm (g i)
    ((C.psi α).map (g j) ≫ (rightTrans m w G a Y α).hom =
      (X.trans α).hom ≫ g i) ↔
    ((D.psi α).map (f j) ≫ (Y.trans α).hom =
      (((limitMap m).obj X).trans α).hom ≫ f i) := by
  dsimp only
  rw [← ((a i).homEquiv _ (Y.val i)).symm.injective.eq_iff]
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc, rightTrans_counit]
  have hn := (m.commPsi α).hom.naturality (g j)
  simp only [Functor.comp_map, Functor.comp_obj] at hn
  rw [← Category.assoc ((m.F i).map ((C.psi α).map (g j))), hn]
  simp only [Category.assoc]
  change _ ↔ (D.psi α).map ((m.F j).map (g j)) ≫
      (D.psi α).map ((a j).counit.app (Y.val j)) ≫ (Y.trans α).hom =
    ((m.commPsi α).inv.app (X.val j) ≫ (m.F i).map (X.trans α).hom) ≫
      (m.F i).map (g i) ≫ (a i).counit.app (Y.val i)
  rw [← cancel_epi ((m.commPsi α).hom.app (X.val j))]
  simp

private def limitHomEquiv (X : LimitCat C) (Y : LimitCat D) :
    ((limitMap m).obj X ⟶ Y) ≃ (X ⟶ (rightFunctor m w G a).obj Y) where
  toFun f := by
    let component (i : I) : (m.F i).obj (X.val i) ⟶ Y.val i := f.app i
    let g (i : I) := (a i).homEquiv (X.val i) (Y.val i) (component i)
    refine { app := g, comm := ?_ }
    intro i j α
    apply (transpose_comm m w G a X Y g α).mpr
    have hg (k : I) : ((a k).homEquiv (X.val k) (Y.val k)).symm (g k) = component k :=
      Equiv.symm_apply_apply _ _
    dsimp only
    rw [hg, hg]
    exact f.comm α
  invFun g := {
    app := fun i => ((a i).homEquiv (X.val i) (Y.val i)).symm (g.app i)
    comm := fun α => (transpose_comm m w G a X Y g.app α).mp (g.comm α) }
  left_inv f := limit_ext (fun i => Equiv.symm_apply_apply _ (f.app i))
  right_inv g := limit_ext (fun i => Equiv.apply_symm_apply _ (g.app i))

private def limitAdj : limitMap m ⊣ rightFunctor m w G a :=
  Adjunction.mkOfHomEquiv {
    homEquiv := limitHomEquiv m w G a
    homEquiv_naturality_left_symm := by
      intro X' X Y f g
      apply limit_ext
      intro i
      change ((a i).homEquiv _ _).symm (f.app i ≫ g.app i) =
        (m.F i).map (f.app i) ≫ ((a i).homEquiv _ _).symm (g.app i)
      exact (a i).homEquiv_naturality_left_symm (f.app i) (g.app i)
    homEquiv_naturality_right := by
      intro X Y Y' f g
      apply limit_ext
      intro i
      change (a i).homEquiv _ _ (f.app i ≫ g.app i) =
        (a i).homEquiv _ _ (f.app i) ≫ (G i).map (g.app i)
      exact (a i).homEquiv_naturality_right (f.app i) (g.app i) }

private def rightEval (i : I) : rightFunctor m w G a ⋙ ev C i ≅ ev D i ⋙ G i :=
  Iso.refl _

end RightAdjoint
end OMA.Mo423628

open OMA.Mo423628

theorem OMA.solution : type_of% @OMA.S_mo_423628.main := by
  constructor
  · exact ⟨Index, inferInstance, diagram, diagram, topMor, topCompatible,
      insert, insert, insertAdj, insertAdj, Discrete.mk false, topCounter⟩
  · intro I _ C D m w G a
    refine ⟨⟨rightFunctor m w G a, ⟨limitAdj m w G a⟩, fun i => ⟨rightEval m w G a i⟩⟩, ?_⟩
    intro insC insD hC hD
    have h (i : I) : Nonempty (insC i ⋙ limitMap m ≅ m.F i ⋙ insD i) :=
      ⟨(((hC i).comp (limitAdj m w G a)).ofNatIsoRight (rightEval m w G a i)).leftAdjointUniq
        ((a i).comp (hD i))⟩
    refine ⟨h, ?_⟩
    intro F' unique hF'
    apply unique
    intro i
    obtain ⟨e⟩ := hF' i
    obtain ⟨d⟩ := h i
    exact ⟨e ≪≫ d.symm⟩
