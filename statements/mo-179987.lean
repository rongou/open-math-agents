import Mathlib.CategoryTheory.Triangulated.TStructure.Basic
import Mathlib.CategoryTheory.Triangulated.Triangulated
import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Category.Grp.Abelian

namespace OMA.S_mo_179987

open CategoryTheory Category Limits Preadditive Pretriangulated Triangulated ZeroObject

universe u v

/-- A Beilinson-Bernstein-Deligne (BBD 1.4.3) recollement of pretriangulated categories:
`D0` (closed stratum), `D01` (ambient category), and `D1` (open stratum),
with adjoint triples `iL ⊣ i ⊣ iR` and `qL ⊣ q ⊣ qR` of triangulated functors. -/
structure Recollement
    (D0 D01 D1 : Type u)
    [Category.{v} D0] [Category.{v} D01] [Category.{v} D1]
    [Preadditive D0] [Preadditive D01] [Preadditive D1]
    [HasZeroObject D0] [HasZeroObject D01] [HasZeroObject D1]
    [HasShift D0 ℤ] [HasShift D01 ℤ] [HasShift D1 ℤ]
    [∀ n : ℤ, (shiftFunctor D0 n).Additive]
    [∀ n : ℤ, (shiftFunctor D01 n).Additive]
    [∀ n : ℤ, (shiftFunctor D1 n).Additive]
    [Pretriangulated D0] [Pretriangulated D01] [Pretriangulated D1] where
  i : D0 ⥤ D01
  iL : D01 ⥤ D0
  iR : D01 ⥤ D0
  q : D01 ⥤ D1
  qL : D1 ⥤ D01
  qR : D1 ⥤ D01
  [i_commShift : i.CommShift ℤ]
  [iL_commShift : iL.CommShift ℤ]
  [iR_commShift : iR.CommShift ℤ]
  [q_commShift : q.CommShift ℤ]
  [qL_commShift : qL.CommShift ℤ]
  [qR_commShift : qR.CommShift ℤ]
  [i_tri : i.IsTriangulated]
  [iL_tri : iL.IsTriangulated]
  [iR_tri : iR.IsTriangulated]
  [q_tri : q.IsTriangulated]
  [qL_tri : qL.IsTriangulated]
  [qR_tri : qR.IsTriangulated]
  adj_iL : iL ⊣ i
  adj_iR : i ⊣ iR
  adj_qL : qL ⊣ q
  adj_qR : q ⊣ qR
  qi_zero : ∀ X : D0, IsZero (q.obj (i.obj X))
  isIso_counit_iL : ∀ X : D0, IsIso (adj_iL.counit.app X)
  isIso_unit_iR : ∀ X : D0, IsIso (adj_iR.unit.app X)
  isIso_unit_qL : ∀ Y : D1, IsIso (adj_qL.unit.app Y)
  isIso_counit_qR : ∀ Y : D1, IsIso (adj_qR.counit.app Y)
  dist_left : ∀ X : D01, ∃ δ : i.obj (iL.obj X) ⟶ (qL.obj (q.obj X))⟦(1 : ℤ)⟧,
    Triangle.mk (adj_qL.counit.app X) (adj_iL.unit.app X) δ ∈ distTriang D01
  dist_right : ∀ X : D01, ∃ δ : qR.obj (q.obj X) ⟶ (i.obj (iR.obj X))⟦(1 : ℤ)⟧,
    Triangle.mk (adj_iR.counit.app X) (adj_qR.unit.app X) δ ∈ distTriang D01

/-- Specification of the BBD 1.4.9 glued t-structure `t = t0 ⊠ t1` along a recollement `R`. -/
def IsGluedTStructure
    {D0 D01 D1 : Type u}
    [Category.{v} D0] [Category.{v} D01] [Category.{v} D1]
    [Preadditive D0] [Preadditive D01] [Preadditive D1]
    [HasZeroObject D0] [HasZeroObject D01] [HasZeroObject D1]
    [HasShift D0 ℤ] [HasShift D01 ℤ] [HasShift D1 ℤ]
    [∀ n : ℤ, (shiftFunctor D0 n).Additive]
    [∀ n : ℤ, (shiftFunctor D01 n).Additive]
    [∀ n : ℤ, (shiftFunctor D1 n).Additive]
    [Pretriangulated D0] [Pretriangulated D01] [Pretriangulated D1]
    (R : Recollement D0 D01 D1)
    (t0 : TStructure D0) (t1 : TStructure D1) (t : TStructure D01) : Prop :=
  (∀ n X, t.le n X ↔ t1.le n (R.q.obj X) ∧ t0.le n (R.iL.obj X)) ∧
  (∀ n X, t.ge n X ↔ t1.ge n (R.q.obj X) ∧ t0.ge n (R.iR.obj X))

/-- Specification of shifting a t-structure by `k : ℤ`. -/
def IsShiftedTStructure
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (t t' : TStructure C) (k : ℤ) : Prop :=
  (∀ n X, t'.le n X ↔ t.le (n + k) X) ∧ (∀ n X, t'.ge n X ↔ t.ge (n + k) X)

/-- Product of two triangulated categories, wrapped as a dedicated type so all
triangulated category instances are canonical and concrete. -/
structure ProdTri (C D : Type u) where
  fst : C
  snd : D

namespace ProdTri

section ProductInstances

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

instance : Category.{v} (ProdTri C D) where
  Hom X Y := (X.fst ⟶ Y.fst) × (X.snd ⟶ Y.snd)
  id X := (𝟙 X.fst, 𝟙 X.snd)
  comp f g := (f.1 ≫ g.1, f.2 ≫ g.2)
  id_comp f := Prod.ext (Category.id_comp f.1) (Category.id_comp f.2)
  comp_id f := Prod.ext (Category.comp_id f.1) (Category.comp_id f.2)
  assoc f g h := Prod.ext (Category.assoc f.1 g.1 h.1) (Category.assoc f.2 g.2 h.2)

variable [Preadditive C] [Preadditive D]

instance : Preadditive (ProdTri C D) where
  homGroup X Y := inferInstanceAs (AddCommGroup ((X.fst ⟶ Y.fst) × (X.snd ⟶ Y.snd)))
  add_comp _ _ _ f g h := Prod.ext (Preadditive.add_comp _ _ _ f.1 g.1 h.1)
    (Preadditive.add_comp _ _ _ f.2 g.2 h.2)
  comp_add _ _ _ f g h := Prod.ext (Preadditive.comp_add _ _ _ f.1 g.1 h.1)
    (Preadditive.comp_add _ _ _ f.2 g.2 h.2)

variable [HasZeroObject C] [HasZeroObject D]

instance : HasZeroObject (ProdTri C D) :=
  ⟨⟨(0 : C), (0 : D)⟩,
    fun _ => ⟨⟨⟨(0, 0)⟩, fun _ => Prod.ext ((isZero_zero C).eq_of_src _ _)
      ((isZero_zero D).eq_of_src _ _)⟩⟩,
    fun _ => ⟨⟨⟨(0, 0)⟩, fun _ => Prod.ext ((isZero_zero C).eq_of_tgt _ _)
      ((isZero_zero D).eq_of_tgt _ _)⟩⟩⟩

variable [HasShift C ℤ] [HasShift D ℤ]

noncomputable instance : HasShift (ProdTri C D) ℤ :=
  hasShiftMk (ProdTri C D) ℤ
    { F := fun n =>
        { obj := fun X => ⟨(shiftFunctor C n).obj X.fst, (shiftFunctor D n).obj X.snd⟩
          map := fun f => ((shiftFunctor C n).map f.1, (shiftFunctor D n).map f.2)
          map_id := fun X => Prod.ext ((shiftFunctor C n).map_id X.fst) ((shiftFunctor D n).map_id X.snd)
          map_comp := fun f g => Prod.ext ((shiftFunctor C n).map_comp f.1 g.1) ((shiftFunctor D n).map_comp f.2 g.2) }
      zero := NatIso.ofComponents
        (fun X =>
          { hom := ((shiftFunctorZero C ℤ).hom.app X.fst, (shiftFunctorZero D ℤ).hom.app X.snd)
            inv := ((shiftFunctorZero C ℤ).inv.app X.fst, (shiftFunctorZero D ℤ).inv.app X.snd)
            hom_inv_id := Prod.ext ((shiftFunctorZero C ℤ).hom_inv_id_app X.fst)
              ((shiftFunctorZero D ℤ).hom_inv_id_app X.snd)
            inv_hom_id := Prod.ext ((shiftFunctorZero C ℤ).inv_hom_id_app X.fst)
              ((shiftFunctorZero D ℤ).inv_hom_id_app X.snd) })
        (fun f => Prod.ext ((shiftFunctorZero C ℤ).hom.naturality f.1)
          ((shiftFunctorZero D ℤ).hom.naturality f.2))
      add := fun n m => NatIso.ofComponents
        (fun X =>
          { hom := ((shiftFunctorAdd C n m).hom.app X.fst, (shiftFunctorAdd D n m).hom.app X.snd)
            inv := ((shiftFunctorAdd C n m).inv.app X.fst, (shiftFunctorAdd D n m).inv.app X.snd)
            hom_inv_id := Prod.ext ((shiftFunctorAdd C n m).hom_inv_id_app X.fst)
              ((shiftFunctorAdd D n m).hom_inv_id_app X.snd)
            inv_hom_id := Prod.ext ((shiftFunctorAdd C n m).inv_hom_id_app X.fst)
              ((shiftFunctorAdd D n m).inv_hom_id_app X.snd) })
        (fun f => Prod.ext ((shiftFunctorAdd C n m).hom.naturality f.1)
          ((shiftFunctorAdd D n m).hom.naturality f.2))
      assoc_hom_app := fun m₁ m₂ m₃ X => by
        have hc1 : ∀ {P Q R : ProdTri C D} (f : P ⟶ Q) (g : Q ⟶ R), (f ≫ g).1 = f.1 ≫ g.1 := fun _ _ => rfl
        have hc2 : ∀ {P Q R : ProdTri C D} (f : P ⟶ Q) (g : Q ⟶ R), (f ≫ g).2 = f.2 ≫ g.2 := fun _ _ => rfl
        have he1 : ∀ {P Q : ProdTri C D} (e : P = Q), (eqToHom e).1 = eqToHom (congrArg ProdTri.fst e) := by
          rintro P _ rfl; rfl
        have he2 : ∀ {P Q : ProdTri C D} (e : P = Q), (eqToHom e).2 = eqToHom (congrArg ProdTri.snd e) := by
          rintro P _ rfl; rfl
        refine Prod.ext ?_ ?_
        · simp only [hc1, he1]
          have h := shiftFunctorAdd_assoc_hom_app m₁ m₂ m₃ X.fst; simpa [shiftFunctorAdd', Category.assoc] using h
        · simp only [hc2, he2]
          have h := shiftFunctorAdd_assoc_hom_app m₁ m₂ m₃ X.snd; simpa [shiftFunctorAdd', Category.assoc] using h
      zero_add_hom_app := fun n X => by
        have hc1 : ∀ {P Q R : ProdTri C D} (f : P ⟶ Q) (g : Q ⟶ R), (f ≫ g).1 = f.1 ≫ g.1 := fun _ _ => rfl
        have hc2 : ∀ {P Q R : ProdTri C D} (f : P ⟶ Q) (g : Q ⟶ R), (f ≫ g).2 = f.2 ≫ g.2 := fun _ _ => rfl
        have he1 : ∀ {P Q : ProdTri C D} (e : P = Q), (eqToHom e).1 = eqToHom (congrArg ProdTri.fst e) := by
          rintro P _ rfl; rfl
        have he2 : ∀ {P Q : ProdTri C D} (e : P = Q), (eqToHom e).2 = eqToHom (congrArg ProdTri.snd e) := by
          rintro P _ rfl; rfl
        refine Prod.ext ?_ ?_
        · simp only [hc1, he1]
          exact shiftFunctorAdd_zero_add_hom_app n X.fst
        · simp only [hc2, he2]
          exact shiftFunctorAdd_zero_add_hom_app n X.snd
      add_zero_hom_app := fun n X => by
        have hc1 : ∀ {P Q R : ProdTri C D} (f : P ⟶ Q) (g : Q ⟶ R), (f ≫ g).1 = f.1 ≫ g.1 := fun _ _ => rfl
        have hc2 : ∀ {P Q R : ProdTri C D} (f : P ⟶ Q) (g : Q ⟶ R), (f ≫ g).2 = f.2 ≫ g.2 := fun _ _ => rfl
        have he1 : ∀ {P Q : ProdTri C D} (e : P = Q), (eqToHom e).1 = eqToHom (congrArg ProdTri.fst e) := by
          rintro P _ rfl; rfl
        have he2 : ∀ {P Q : ProdTri C D} (e : P = Q), (eqToHom e).2 = eqToHom (congrArg ProdTri.snd e) := by
          rintro P _ rfl; rfl
        refine Prod.ext ?_ ?_
        · simp only [hc1, he1]
          exact shiftFunctorAdd_add_zero_hom_app n X.fst
        · simp only [hc2, he2]
          exact shiftFunctorAdd_add_zero_hom_app n X.snd }

variable [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]

instance (n : ℤ) : (shiftFunctor (ProdTri C D) n).Additive where
  map_add := fun {_ _} {f g} => Prod.ext ((shiftFunctor C n).map_add (f := f.1) (g := g.1)) ((shiftFunctor D n).map_add (f := f.2) (g := g.2))

/-- Project a triangle in `ProdTri C D` to `C`. -/
def triangleFst (T : Triangle (ProdTri C D)) : Triangle C :=
  Triangle.mk T.mor₁.1 T.mor₂.1 T.mor₃.1

/-- Project a triangle in `ProdTri C D` to `D`. -/
def triangleSnd (T : Triangle (ProdTri C D)) : Triangle D :=
  Triangle.mk T.mor₁.2 T.mor₂.2 T.mor₃.2

variable [Pretriangulated C] [Pretriangulated D]

noncomputable instance : Pretriangulated (ProdTri C D) where
  distinguishedTriangles := { T | triangleFst T ∈ distTriang C ∧ triangleSnd T ∈ distTriang D }
  isomorphic_distinguished T₁ hT₁ T₂ e :=
    ⟨isomorphic_distinguished _ hT₁.1 _
      (Triangle.isoMk _ _
        { hom := e.hom.hom₁.1, inv := e.inv.hom₁.1,
          hom_inv_id := congrArg Prod.fst (congrArg TriangleMorphism.hom₁ e.hom_inv_id),
          inv_hom_id := congrArg Prod.fst (congrArg TriangleMorphism.hom₁ e.inv_hom_id) }
        { hom := e.hom.hom₂.1, inv := e.inv.hom₂.1,
          hom_inv_id := congrArg Prod.fst (congrArg TriangleMorphism.hom₂ e.hom_inv_id),
          inv_hom_id := congrArg Prod.fst (congrArg TriangleMorphism.hom₂ e.inv_hom_id) }
        { hom := e.hom.hom₃.1, inv := e.inv.hom₃.1,
          hom_inv_id := congrArg Prod.fst (congrArg TriangleMorphism.hom₃ e.hom_inv_id),
          inv_hom_id := congrArg Prod.fst (congrArg TriangleMorphism.hom₃ e.inv_hom_id) }
        (congrArg Prod.fst e.hom.comm₁) (congrArg Prod.fst e.hom.comm₂)
        (congrArg Prod.fst e.hom.comm₃)),
     isomorphic_distinguished _ hT₁.2 _
      (Triangle.isoMk _ _
        { hom := e.hom.hom₁.2, inv := e.inv.hom₁.2,
          hom_inv_id := congrArg Prod.snd (congrArg TriangleMorphism.hom₁ e.hom_inv_id),
          inv_hom_id := congrArg Prod.snd (congrArg TriangleMorphism.hom₁ e.inv_hom_id) }
        { hom := e.hom.hom₂.2, inv := e.inv.hom₂.2,
          hom_inv_id := congrArg Prod.snd (congrArg TriangleMorphism.hom₂ e.hom_inv_id),
          inv_hom_id := congrArg Prod.snd (congrArg TriangleMorphism.hom₂ e.inv_hom_id) }
        { hom := e.hom.hom₃.2, inv := e.inv.hom₃.2,
          hom_inv_id := congrArg Prod.snd (congrArg TriangleMorphism.hom₃ e.hom_inv_id),
          inv_hom_id := congrArg Prod.snd (congrArg TriangleMorphism.hom₃ e.inv_hom_id) }
        (congrArg Prod.snd e.hom.comm₁) (congrArg Prod.snd e.hom.comm₂)
        (congrArg Prod.snd e.hom.comm₃))⟩
  contractible_distinguished X := by
    have hz1 : IsZero (0 : ProdTri C D).fst :=
      (IsZero.iff_id_eq_zero _).mpr (congrArg Prod.fst ((IsZero.iff_id_eq_zero _).mp (isZero_zero (ProdTri C D))))
    have hz2 : IsZero (0 : ProdTri C D).snd :=
      (IsZero.iff_id_eq_zero _).mpr (congrArg Prod.snd ((IsZero.iff_id_eq_zero _).mp (isZero_zero (ProdTri C D))))
    exact
      ⟨isomorphic_distinguished _ (contractible_distinguished X.fst) _
        (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (IsZero.iso hz1 (isZero_zero C))
          (by change 𝟙 X.fst ≫ 𝟙 X.fst = 𝟙 X.fst ≫ 𝟙 X.fst; rfl)
          (by apply (isZero_zero C).eq_of_tgt)
          (by apply hz1.eq_of_src)),
       isomorphic_distinguished _ (contractible_distinguished X.snd) _
        (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (IsZero.iso hz2 (isZero_zero D))
          (by change 𝟙 X.snd ≫ 𝟙 X.snd = 𝟙 X.snd ≫ 𝟙 X.snd; rfl)
          (by apply (isZero_zero D).eq_of_tgt)
          (by apply hz2.eq_of_src))⟩
  distinguished_cocone_triangle f := by
    obtain ⟨Z₁, g₁, h₁, mem₁⟩ := distinguished_cocone_triangle f.1
    obtain ⟨Z₂, g₂, h₂, mem₂⟩ := distinguished_cocone_triangle f.2
    exact ⟨⟨Z₁, Z₂⟩, (g₁, g₂), (h₁, h₂), ⟨mem₁, mem₂⟩⟩
  rotate_distinguished_triangle T := by
    have h1 : triangleFst T.rotate = (triangleFst T).rotate := rfl
    have h2 : triangleSnd T.rotate = (triangleSnd T).rotate := rfl
    exact
      ⟨fun h => ⟨h1.symm ▸ (rotate_distinguished_triangle (triangleFst T)).mp h.1,
                 h2.symm ▸ (rotate_distinguished_triangle (triangleSnd T)).mp h.2⟩,
       fun h => ⟨(rotate_distinguished_triangle (triangleFst T)).mpr (h1 ▸ h.1),
                 (rotate_distinguished_triangle (triangleSnd T)).mpr (h2 ▸ h.2)⟩⟩
  complete_distinguished_triangle_morphism T₁ T₂ h₁ h₂ a b comm := by
    obtain ⟨c₁, hc₁, hd₁⟩ := complete_distinguished_triangle_morphism _ _ h₁.1 h₂.1
      a.1 b.1 (congrArg Prod.fst comm)
    obtain ⟨c₂, hc₂, hd₂⟩ := complete_distinguished_triangle_morphism _ _ h₁.2 h₂.2
      a.2 b.2 (congrArg Prod.snd comm)
    exact ⟨(c₁, c₂), Prod.ext hc₁ hc₂, Prod.ext hd₁ hd₂⟩

variable [IsTriangulated C] [IsTriangulated D]

instance : IsTriangulated (ProdTri C D) where
  octahedron_axiom {X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ u₁₂ u₂₃ u₁₃} comm {v₁₂ w₁₂} h₁₂ {v₂₃ w₂₃} h₂₃ {v₁₃ w₁₃} h₁₃ := by
    rcases h₁₂ with ⟨h₁₂a, h₁₂b⟩
    rcases h₂₃ with ⟨h₂₃a, h₂₃b⟩
    rcases h₁₃ with ⟨h₁₃a, h₁₃b⟩
    obtain ⟨o₁⟩ := IsTriangulated.octahedron_axiom (C := C) (congrArg Prod.fst comm) h₁₂a h₂₃a h₁₃a
    obtain ⟨o₂⟩ := IsTriangulated.octahedron_axiom (C := D) (congrArg Prod.snd comm) h₁₂b h₂₃b h₁₃b
    exact ⟨{
      m₁ := (o₁.m₁, o₂.m₁)
      m₃ := (o₁.m₃, o₂.m₃)
      comm₁ := Prod.ext o₁.comm₁ o₂.comm₁
      comm₂ := Prod.ext o₁.comm₂ o₂.comm₂
      comm₃ := Prod.ext o₁.comm₃ o₂.comm₃
      comm₄ := Prod.ext o₁.comm₄ o₂.comm₄
      mem := ⟨o₁.mem, o₂.mem⟩ }⟩

end ProductInstances

end ProdTri

/-- Main theorem for MO-179987 (Composition of t-structures par recollement):
1. BBD Theorem 1.4.9: Every recollement `R` on a triangulated category uniquely glues any pair
   of t-structures `(t0, t1)` into a t-structure `t0 ⊠ t1`.
2. Associativity under Adjoint-Square Compatibility: For a 3-step nested recollement satisfying
   the functorial closed-inclusion, open-restriction, and left/right-adjoint base-change squares,
   the mate squares commute and gluing is strictly associative: `(t0 ⊠ t1) ⊠ t2 = t0 ⊠ (t1 ⊠ t2)`.
3. Concrete Associative Realization: On `D = DerivedCategory AddCommGrpCat.{0}`, the standard 3-step
   product stratification realizes all compatibility squares and strict associativity.
4. Concrete Non-Associativity Counterexample: On the same `D = DerivedCategory AddCommGrpCat.{0}`,
   breaking the adjoint-square compatibility (while preserving closed-inclusion compatibility
   `R0_12'.i ≅ R01.i ⋙ R012.i`) produces glued t-structures with `(t0 ⊠ t1) ⊠ t2 ≠ t0 ⊠' (t1 ⊠ t2)`. -/
theorem main :
    -- Part 1: BBD Theorem 1.4.9 (existence and uniqueness of recollement gluing)
    (∀ {D0 D01 D1 : Type u}
      [Category.{v} D0] [Category.{v} D01] [Category.{v} D1]
      [Preadditive D0] [Preadditive D01] [Preadditive D1]
      [HasZeroObject D0] [HasZeroObject D01] [HasZeroObject D1]
      [HasShift D0 ℤ] [HasShift D01 ℤ] [HasShift D1 ℤ]
      [∀ n : ℤ, (shiftFunctor D0 n).Additive]
      [∀ n : ℤ, (shiftFunctor D01 n).Additive]
      [∀ n : ℤ, (shiftFunctor D1 n).Additive]
      [Pretriangulated D0] [Pretriangulated D01] [Pretriangulated D1]
      [IsTriangulated D01]
      (R : Recollement D0 D01 D1) (t0 : TStructure D0) (t1 : TStructure D1),
      ∃! t : TStructure D01, IsGluedTStructure R t0 t1 t) ∧
    -- Part 2: Associativity under functorial adjoint-square compatibility
    (∀ {D0 D1 D2 D01 D12 D012 : Type u}
      [Category.{v} D0] [Category.{v} D1] [Category.{v} D2]
      [Category.{v} D01] [Category.{v} D12] [Category.{v} D012]
      [Preadditive D0] [Preadditive D1] [Preadditive D2]
      [Preadditive D01] [Preadditive D12] [Preadditive D012]
      [HasZeroObject D0] [HasZeroObject D1] [HasZeroObject D2]
      [HasZeroObject D01] [HasZeroObject D12] [HasZeroObject D012]
      [HasShift D0 ℤ] [HasShift D1 ℤ] [HasShift D2 ℤ]
      [HasShift D01 ℤ] [HasShift D12 ℤ] [HasShift D012 ℤ]
      [∀ n : ℤ, (shiftFunctor D0 n).Additive]
      [∀ n : ℤ, (shiftFunctor D1 n).Additive]
      [∀ n : ℤ, (shiftFunctor D2 n).Additive]
      [∀ n : ℤ, (shiftFunctor D01 n).Additive]
      [∀ n : ℤ, (shiftFunctor D12 n).Additive]
      [∀ n : ℤ, (shiftFunctor D012 n).Additive]
      [Pretriangulated D0] [Pretriangulated D1] [Pretriangulated D2]
      [Pretriangulated D01] [Pretriangulated D12] [Pretriangulated D012]
      (R01 : Recollement D0 D01 D1)
      (R012 : Recollement D01 D012 D2)
      (R12 : Recollement D1 D12 D2)
      (R0_12 : Recollement D0 D012 D12),
      Nonempty (R0_12.i ≅ R01.i ⋙ R012.i) →
      Nonempty (R012.q ≅ R0_12.q ⋙ R12.q) →
      Nonempty (R12.i ⋙ R0_12.qR ≅ R01.qR ⋙ R012.i) →
      Nonempty (R12.i ⋙ R0_12.qL ≅ R01.qL ⋙ R012.i) →
      (Nonempty (R0_12.iL ≅ R012.iL ⋙ R01.iL) ∧
       Nonempty (R0_12.iR ≅ R012.iR ⋙ R01.iR) ∧
       Nonempty (R012.iL ⋙ R01.q ≅ R0_12.q ⋙ R12.iL) ∧
       Nonempty (R012.iR ⋙ R01.q ≅ R0_12.q ⋙ R12.iR)) ∧
      (∀ (t0 : TStructure D0) (t1 : TStructure D1) (t2 : TStructure D2)
        (t01 : TStructure D01) (tL : TStructure D012)
        (t12 : TStructure D12) (tR : TStructure D012),
        IsGluedTStructure R01 t0 t1 t01 →
        IsGluedTStructure R012 t01 t2 tL →
        IsGluedTStructure R12 t1 t2 t12 →
        IsGluedTStructure R0_12 t0 t12 tR →
        tL = tR)) ∧
    -- Part 3: Concrete associative 3-stratification on DerivedCategory AddCommGrpCat.{0}
    (letI := HasDerivedCategory.standard AddCommGrpCat.{0}
     ∃ (R01 : Recollement (DerivedCategory AddCommGrpCat.{0})
          (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0}))
          (DerivedCategory AddCommGrpCat.{0}))
       (R012 : Recollement
          (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0}))
          (ProdTri (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0}))
            (DerivedCategory AddCommGrpCat.{0}))
          (DerivedCategory AddCommGrpCat.{0}))
       (R12 : Recollement (DerivedCategory AddCommGrpCat.{0})
          (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0}))
          (DerivedCategory AddCommGrpCat.{0}))
       (R0_12 : Recollement (DerivedCategory AddCommGrpCat.{0})
          (ProdTri (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0}))
            (DerivedCategory AddCommGrpCat.{0}))
          (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0}))),
       Nonempty (R0_12.i ≅ R01.i ⋙ R012.i) ∧
       Nonempty (R012.q ≅ R0_12.q ⋙ R12.q) ∧
       Nonempty (R12.i ⋙ R0_12.qR ≅ R01.qR ⋙ R012.i) ∧
       Nonempty (R12.i ⋙ R0_12.qL ≅ R01.qL ⋙ R012.i)) ∧
    -- Part 4: Concrete non-associativity counterexample on DerivedCategory AddCommGrpCat.{0}
    (letI := HasDerivedCategory.standard AddCommGrpCat.{0}
     ∃ (R01 : Recollement (DerivedCategory AddCommGrpCat.{0})
          (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0}))
          (DerivedCategory AddCommGrpCat.{0}))
       (R012 : Recollement
          (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0}))
          (ProdTri (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0}))
            (DerivedCategory AddCommGrpCat.{0}))
          (DerivedCategory AddCommGrpCat.{0}))
       (R12 : Recollement (DerivedCategory AddCommGrpCat.{0})
          (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0}))
          (DerivedCategory AddCommGrpCat.{0}))
       (R0_12' : Recollement (DerivedCategory AddCommGrpCat.{0})
          (ProdTri (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0}))
            (DerivedCategory AddCommGrpCat.{0}))
          (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0})))
       (t2 : TStructure (DerivedCategory AddCommGrpCat.{0}))
       (t01 : TStructure (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0})))
       (tL : TStructure (ProdTri (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0}))
            (DerivedCategory AddCommGrpCat.{0})))
       (t12 : TStructure (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0})))
       (tR : TStructure (ProdTri (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0}))
            (DerivedCategory AddCommGrpCat.{0}))),
       Nonempty (R0_12'.i ≅ R01.i ⋙ R012.i) ∧
       IsShiftedTStructure (DerivedCategory.TStructure.t (C := AddCommGrpCat.{0})) t2 (-1) ∧
       IsGluedTStructure R01 (DerivedCategory.TStructure.t (C := AddCommGrpCat.{0})) (DerivedCategory.TStructure.t (C := AddCommGrpCat.{0})) t01 ∧
       IsGluedTStructure R012 t01 t2 tL ∧
       IsGluedTStructure R12 (DerivedCategory.TStructure.t (C := AddCommGrpCat.{0})) t2 t12 ∧
       IsGluedTStructure R0_12' (DerivedCategory.TStructure.t (C := AddCommGrpCat.{0})) t12 tR ∧
       tL ≠ tR) := by
  sorry

end OMA.S_mo_179987
