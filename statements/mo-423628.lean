import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Colimits of Diagrams of Categories and Functors Between Them (MO 423628)

Consider two diagrams `{C_i}_{i ∈ I}` and `{D_i}_{i ∈ I}` of categories indexed by a small category
`I`, with transition functors `φ_α : C_i ⥤ C_j` admitting right adjoints `ψ_α : C_j ⥤ C_i`
(and similarly for `D`). Passing to right adjoints gives opposite diagrams `{C_i}_{i ∈ I^op}` and
`{D_i}_{i ∈ I^op}` whose pseudolimits `LimitCat C` and `LimitCat D` model `colim_{i ∈ I} C_i` and
`colim_{i ∈ I} D_i` in the category of cocomplete categories with continuous functors.

Given a family of functors `F_i : C_i ⥤ D_i` commuting with the right adjoints `ψ_α`, we obtain a
canonical induced functor `limitMap m : LimitCat C ⥤ LimitCat D` satisfying
`ev C i ⋙ F_i = limitMap m ⋙ ev D i`. Let `ins_i^C ⊣ ev_i^C` and `ins_i^D ⊣ ev_i^D` denote the
left adjoints to the tautological evaluation functors.

We answer both questions of MO 423628:
1. **(Negative in general)**: Without assuming each `F_i` is continuous (colimit-preserving),
   `ins_i^C ⋙ limitMap m ≅ F_i ⋙ ins_i^D` fails in general — even for a finite discrete index
   category and complete, cocomplete categories `C_i = D_i` with functors `F_i` commuting strictly
   with both left and right adjoints.
2. **(Positive for continuous / left-adjoint `F_i`)**: If each `F_i` admits a right adjoint
   `F_i ⊣ G_i` and `F` commutes with both the left adjoints `φ_α` and their right adjoints `ψ_α`
   (via the Beck–Chevalley mate), then:
   - `limitMap m` admits a right adjoint `Gtilde : LimitCat D ⥤ LimitCat C` with
     `Gtilde ⋙ ev C i ≅ ev D i ⋙ G_i`;
   - `ins_i^C ⋙ limitMap m ≅ F_i ⋙ ins_i^D` for every `i : I`;
   - consequently, `limitMap m` agrees up to natural isomorphism with the colimit-induced functor
     determined by the universal property of `colim_{i ∈ I} C_i ≃ LimitCat C`.
-/

namespace OMA.S_mo_423628

open CategoryTheory

universe u v

/-- A diagram of categories indexed by `I` with left-adjoint transition functors `phi α` and
chosen right adjoints `psi α` forming a pseudofunctor on `I^op`. -/
structure AdjointDiagram (I : Type u) [Category.{v} I] where
  C : I → Type u
  catC : ∀ i, Category.{v} (C i)
  phi : ∀ {i j : I}, (i ⟶ j) → (C i ⥤ C j)
  psi : ∀ {i j : I}, (i ⟶ j) → (C j ⥤ C i)
  adj : ∀ {i j : I} (α : i ⟶ j), phi α ⊣ psi α
  psiId : ∀ i : I, psi (𝟙 i) ≅ 𝟭 (C i)
  psiComp : ∀ {i j k : I} (α : i ⟶ j) (β : j ⟶ k), psi (α ≫ β) ≅ psi β ⋙ psi α

instance instCatC {I : Type u} [Category.{v} I] (D : AdjointDiagram.{u, v} I) (i : I) :
    Category.{v} (D.C i) :=
  D.catC i

/-- The pseudolimit category `LimitCat D = lim_{i ∈ I^op} D.C i`: compatible families `(val i)`
with structure isomorphisms `trans α : (psi α).obj (val j) ≅ val i`. -/
structure LimitCat {I : Type u} [Category.{v} I] (D : AdjointDiagram.{u, v} I) where
  val : ∀ i : I, D.C i
  trans : ∀ {i j : I} (α : i ⟶ j), (D.psi α).obj (val j) ≅ val i
  trans_id : ∀ i : I, (trans (𝟙 i)).hom = (D.psiId i).hom.app (val i)
  trans_comp : ∀ {i j k : I} (α : i ⟶ j) (β : j ⟶ k),
    (trans (α ≫ β)).hom =
      (D.psiComp α β).hom.app (val k) ≫ (D.psi α).map (trans β).hom ≫ (trans α).hom

/-- Morphisms in the pseudolimit `lim_{i ∈ I^op} D.C i`. -/
structure LimitHom {I : Type u} [Category.{v} I] {D : AdjointDiagram.{u, v} I}
    (X Y : LimitCat D) where
  app : ∀ i : I, X.val i ⟶ Y.val i
  comm : ∀ {i j : I} (α : i ⟶ j),
    (D.psi α).map (app j) ≫ (Y.trans α).hom = (X.trans α).hom ≫ app i

instance limitCategory {I : Type u} [Category.{v} I] (D : AdjointDiagram.{u, v} I) :
    Category.{max u v} (LimitCat D) where
  Hom X Y := LimitHom X Y
  id X := {
    app := fun i => 𝟙 (X.val i)
    comm := fun α => by simp
  }
  comp f g := {
    app := fun i => f.app i ≫ g.app i
    comm := fun α => by
      rw [Functor.map_comp, Category.assoc, g.comm α, ← Category.assoc, f.comm α, Category.assoc]
  }
  id_comp f := by
    cases f
    congr
    funext i
    exact Category.id_comp _
  comp_id f := by
    cases f
    congr
    funext i
    exact Category.comp_id _
  assoc f g h := by
    cases f
    cases g
    cases h
    congr
    funext i
    exact Category.assoc _ _ _

/-- The tautological evaluation functor `ev_i : lim_{j ∈ I^op} D.C j ⥤ D.C i`. -/
def ev {I : Type u} [Category.{v} I] (D : AdjointDiagram.{u, v} I) (i : I) :
    LimitCat D ⥤ D.C i where
  obj X := X.val i
  map f := f.app i
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A morphism between the opposite diagrams `{C_i}_{I^op}` and `{D_i}_{I^op}`: functors
`F i : C.C i ⥤ D.C i` commuting coherently with the right adjoints `psi α`. -/
structure DiagramMor {I : Type u} [Category.{v} I]
    (C D : AdjointDiagram.{u, v} I) where
  F : ∀ i : I, C.C i ⥤ D.C i
  commPsi : ∀ {i j : I} (α : i ⟶ j), C.psi α ⋙ F i ≅ F j ⋙ D.psi α
  commPsi_id : ∀ (i : I) (X : C.C i),
    (commPsi (𝟙 i)).hom.app X ≫ (D.psiId i).hom.app ((F i).obj X) =
      (F i).map ((C.psiId i).hom.app X)
  commPsi_comp : ∀ {i j k : I} (α : i ⟶ j) (β : j ⟶ k) (X : C.C k),
    (F i).map ((C.psiComp α β).hom.app X) ≫
        (commPsi α).hom.app ((C.psi β).obj X) ≫
        (D.psi α).map ((commPsi β).hom.app X) =
      (commPsi (α ≫ β)).hom.app X ≫ (D.psiComp α β).hom.app ((F k).obj X)

/-- The canonical functor `limitMap m : LimitCat C ⥤ LimitCat D` induced by a morphism `m`
between the opposite diagrams, satisfying `ev C i ⋙ m.F i = limitMap m ⋙ ev D i`. -/
def limitMap {I : Type u} [Category.{v} I] {C D : AdjointDiagram.{u, v} I}
    (m : DiagramMor C D) : LimitCat C ⥤ LimitCat D where
  obj X := {
    val := fun i => (m.F i).obj (X.val i)
    trans := fun α => (m.commPsi α).symm.app (X.val _) ≪≫ (m.F _).mapIso (X.trans α)
    trans_id := fun i => by
      dsimp
      rw [X.trans_id, ← m.commPsi_id i (X.val i), ← Category.assoc]
      have h : (m.commPsi (𝟙 i)).inv.app (X.val i) ≫ (m.commPsi (𝟙 i)).hom.app (X.val i) =
          𝟙 ((D.psi (𝟙 i)).obj ((m.F i).obj (X.val i))) :=
        Iso.inv_hom_id_app (m.commPsi (𝟙 i)) (X.val i)
      rw [h, Category.id_comp]
    trans_comp := fun {i j k} α β => by
      dsimp
      rw [X.trans_comp α β, Functor.map_comp, Functor.map_comp]
      have hnat : (D.psi α).map ((m.F j).map (X.trans β).hom) ≫ (m.commPsi α).inv.app (X.val j) =
          (m.commPsi α).inv.app ((C.psi β).obj (X.val k)) ≫ (m.F i).map ((C.psi α).map (X.trans β).hom) :=
        (m.commPsi α).inv.naturality (X.trans β).hom
      have hcomp := m.commPsi_comp α β (X.val k)
      have h1 : (m.commPsi (α ≫ β)).inv.app (X.val k) ≫ (m.F i).map ((C.psiComp α β).hom.app (X.val k)) =
          (D.psiComp α β).hom.app ((m.F k).obj (X.val k)) ≫
            (D.psi α).map ((m.commPsi β).inv.app (X.val k)) ≫
            (m.commPsi α).inv.app ((C.psi β).obj (X.val k)) := by
        rw [← Category.assoc]
        apply (Iso.eq_comp_inv ((m.commPsi α).app ((C.psi β).obj (X.val k)))).mpr
        rw [Category.assoc]
        apply (Iso.eq_comp_inv ((D.psi α).mapIso ((m.commPsi β).app (X.val k)))).mpr
        dsimp
        rw [Category.assoc, Category.assoc, hcomp, ← Category.assoc]
        have hid : (m.commPsi (α ≫ β)).inv.app (X.val k) ≫ (m.commPsi (α ≫ β)).hom.app (X.val k) =
            𝟙 _ := Iso.inv_hom_id_app (m.commPsi (α ≫ β)) (X.val k)
        rw [hid]; exact Category.id_comp _
      rw [← Category.assoc, ← Category.assoc, h1]
      simp only [Category.assoc, Functor.map_comp]
      rw [← Category.assoc ((m.commPsi α).inv.app ((C.psi β).obj (X.val k))), ← hnat]
      simp only [Category.assoc]
  }
  map f := {
    app := fun i => (m.F i).map (f.app i)
    comm := fun {i j} α => by
      dsimp
      have hnat : (D.psi α).map ((m.F j).map (f.app j)) ≫ (m.commPsi α).inv.app _ =
          (m.commPsi α).inv.app _ ≫ (m.F i).map ((C.psi α).map (f.app j)) :=
        (m.commPsi α).inv.naturality (f.app j)
      rw [← Category.assoc, hnat, Category.assoc, ← Functor.map_comp, f.comm α,
        Functor.map_comp, Category.assoc]
  }
  map_id X := by
    congr
    funext i
    exact (m.F i).map_id (X.val i)
  map_comp f g := by
    congr
    funext i
    exact (m.F i).map_comp (f.app i) (g.app i)

/-- Compatibility of a `DiagramMor` with the left-adjoint transition functors `phi α`:
natural isomorphisms `commPhi α : C.phi α ⋙ m.F j ≅ m.F i ⋙ D.phi α` whose Beck–Chevalley
mate along `phi α ⊣ psi α` coincides with `m.commPsi α`. -/
structure CompatibleWithLeftAdjoints {I : Type u} [Category.{v} I]
    {C D : AdjointDiagram.{u, v} I} (m : DiagramMor C D) where
  commPhi : ∀ {i j : I} (α : i ⟶ j), C.phi α ⋙ m.F j ≅ m.F i ⋙ D.phi α
  mate_eq : ∀ {i j : I} (α : i ⟶ j) (X : C.C j),
    (m.commPsi α).hom.app X =
      (D.adj α).unit.app ((m.F i).obj ((C.psi α).obj X)) ≫
        (D.psi α).map ((commPhi α).inv.app ((C.psi α).obj X)) ≫
        (D.psi α).map ((m.F j).map ((C.adj α).counit.app X))

/-- **Main Theorem (MO 423628)**:
1. *(Answer to (1): False in general)* There exist a small index category `I`, adjoint diagrams
   `C, D : AdjointDiagram I`, a morphism `m : DiagramMor C D` compatible with both left and right
   adjoints (`CompatibleWithLeftAdjoints m`), and left adjoints `insC i ⊣ ev C i`, `insD i ⊣ ev D i`
   for all `i : I`, such that `insC i ⋙ limitMap m` and `m.F i ⋙ insD i` are **not** naturally
   isomorphic for some `i : I`.
2. *(Answer to (2): True when each `F_i` is continuous / admits a right adjoint `G_i`)* For any
   `I`, `C, D : AdjointDiagram I`, `m : DiagramMor C D`, `CompatibleWithLeftAdjoints m`, and right
   adjoints `adjF i : m.F i ⊣ G i`:
   (a) `limitMap m` admits a right adjoint `Gtilde : LimitCat D ⥤ LimitCat C` satisfying
       `Gtilde ⋙ ev C i ≅ ev D i ⋙ G i` for all `i : I`;
   (b) for every `i : I` and any left adjoints `insC i ⊣ ev C i` and `insD i ⊣ ev D i`, there is a
       natural isomorphism `insC i ⋙ limitMap m ≅ m.F i ⋙ insD i`;
   (c) any functor `F' : LimitCat C ⥤ LimitCat D` satisfying the colimit universal property
       (uniqueness from precompositions with `insC`) and `∀ i, insC i ⋙ F' ≅ m.F i ⋙ insD i`
       satisfies `F' ≅ limitMap m`. -/
theorem main :
    (∃ (I : Type 0) (_ : Category.{0} I) (C D : AdjointDiagram.{0, 0} I)
        (m : DiagramMor C D) (_ : CompatibleWithLeftAdjoints m)
        (insC : ∀ i : I, C.C i ⥤ LimitCat C) (insD : ∀ i : I, D.C i ⥤ LimitCat D)
        (_ : ∀ i : I, insC i ⊣ ev C i) (_ : ∀ i : I, insD i ⊣ ev D i)
        (i : I),
        IsEmpty (insC i ⋙ limitMap m ≅ m.F i ⋙ insD i)) ∧
    (∀ (I : Type u) [Category.{v} I] (C D : AdjointDiagram.{u, v} I)
        (m : DiagramMor C D) (_ : CompatibleWithLeftAdjoints m)
        (G : ∀ i : I, D.C i ⥤ C.C i) (_ : ∀ i : I, m.F i ⊣ G i),
        (∃ (Gtilde : LimitCat D ⥤ LimitCat C),
          Nonempty (limitMap m ⊣ Gtilde) ∧
          ∀ i : I, Nonempty (Gtilde ⋙ ev C i ≅ ev D i ⋙ G i)) ∧
        (∀ (insC : ∀ i : I, C.C i ⥤ LimitCat C) (insD : ∀ i : I, D.C i ⥤ LimitCat D),
          (∀ i : I, insC i ⊣ ev C i) → (∀ i : I, insD i ⊣ ev D i) →
          (∀ i : I, Nonempty (insC i ⋙ limitMap m ≅ m.F i ⋙ insD i)) ∧
          (∀ (F' : LimitCat C ⥤ LimitCat D),
            (∀ (H₁ H₂ : LimitCat C ⥤ LimitCat D),
              (∀ i : I, Nonempty (insC i ⋙ H₁ ≅ insC i ⋙ H₂)) → Nonempty (H₁ ≅ H₂)) →
            (∀ i : I, Nonempty (insC i ⋙ F' ≅ m.F i ⋙ insD i)) →
            Nonempty (F' ≅ limitMap m)))) := by
  sorry

end OMA.S_mo_423628
