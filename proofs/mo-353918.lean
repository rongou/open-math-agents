import OMAStatements.S_mo_353918
import Mathlib

-- Problem: mo-353918
-- Upstream: https://mathoverflow.net/questions/353918
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_353918
open CategoryTheory OMA.S_mo_353918
universe u v

theorem hom_ext {A B C : Type*} [Category A] [Category B] [Category C]
    {F : A ⥤ C} {G : B ⥤ C} {P Q : TwoFiberProd F G}
    {a b : P ⟶ Q} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b := by
  change TwoFiberProd.Hom P Q at a b
  cases a
  cases b
  cases h1
  cases h2
  rfl

theorem pointwise {I : Type} {X : I → Type} [∀ i, Groupoid.{0} (X i)]
    {Y Z : Type} [Groupoid.{0} Y] [Groupoid.{0} Z]
    (f : ∀ i, X i ⥤ Z) (g : Y ⥤ Z) :
    (pointwiseComparison f g).IsEquivalence := by
  constructor
  · constructor
    intro P Q a b h
    change Sigma.SigmaHom P Q at a b
    cases a with
    | mk a =>
      cases b with
      | mk b =>
        congr 1
        apply hom_ext
        · have h' := congrArg TwoFiberProd.Hom.fst h
          exact (Sigma.incl _).map_injective h'
        · have h' := congrArg TwoFiberProd.Hom.snd h
          exact h'
  · constructor
    rintro ⟨i,p⟩ ⟨j,q⟩ a
    change TwoFiberProd.Hom _ _ at a
    cases a with
    | mk a b h =>
      change Sigma.SigmaHom (⟨i,p.fst⟩ : Σ i, X i) ⟨j,q.fst⟩ at a
      cases a with
      | mk a =>
        exact ⟨Sigma.SigmaHom.mk ⟨a,b,h⟩, rfl⟩
  · apply Functor.essSurj_of_surj
    rintro ⟨⟨i,x⟩,y,e⟩
    exact ⟨⟨i,⟨x,y,e⟩⟩, rfl⟩

def cPull (G : Type) [AddGroup G] {S T : Type} (a : S ⟶ T) :
    ClassifyingFiber G T ⥤ ClassifyingFiber G S where
  obj _ := ⟨PUnit.unit⟩
  map h := fun s => h (a s)
  map_id _ := rfl
  map_comp _ _ := rfl

def cIso (G : Type) [AddGroup G] (T : Type) (x y : ClassifyingFiber G T) : x ≅ y where
  hom := fun _ => 0
  inv := fun _ => 0
  hom_inv_id := by funext t; exact zero_add 0
  inv_hom_id := by funext t; exact zero_add 0

def cStack (G : Type) [AddGroup G] : GroupoidStack Type where
  fiber T := ClassifyingFiber G T
  instGroupoid := classifyingFiberGroupoid G
  pull := cPull G
  pullId T := NatIso.ofComponents (fun x => cIso G T _ _) (by
    intro x y h
    funext t
    exact (add_zero _).trans (zero_add _).symm)
  pullComp a b := NatIso.ofComponents (fun x => cIso G _ _ _) (by
    intro x y h
    funext t
    exact (add_zero _).trans (zero_add _).symm)
  descent D := by
    constructor
    · constructor
      intro P Q a b h
      funext t
      obtain ⟨i,s,hs⟩ := Limits.Cofan.inj_jointly_surjective_of_isColimit D.isColimit t
      have hh := congrFun (congrFun h i) s
      change a (D.incl i s) = b (D.incl i s) at hh
      change D.incl i s = t at hs
      simpa only [hs] using hh
    · constructor
      intro P Q a
      let c : Limits.Cofan D.part := Limits.Cofan.mk G (fun i => TypeCat.ofHom (a i))
      refine ⟨fun t => D.isColimit.desc c t, ?_⟩
      funext i s
      have hh := congrArg (fun k : D.part i ⟶ G => k s) (D.isColimit.fac c ⟨i⟩)
      exact hh
    · apply Functor.essSurj_of_surj
      intro x
      refine ⟨⟨PUnit.unit⟩, ?_⟩
      funext i
      cases x i with
      | mk z => cases z; rfl

def cMapApp (G H : Type) [AddGroup G] [AddGroup H] (T : Type) :
    ClassifyingFiber G T ⥤ ClassifyingFiber H T where
  obj _ := ⟨PUnit.unit⟩
  map _ := fun _ => 0
  map_id _ := rfl
  map_comp _ _ := by funext t; exact (zero_add 0).symm

def cMap (G H : Type) [AddGroup G] [AddGroup H] :
    StackMorphism (cStack G) (cStack H) where
  app := cMapApp G H
  comm a := NatIso.ofComponents (fun x => cIso H _ _ _) (by
    intro x y h
    funext t
    rfl)

end OMA.Aux_mo_353918

namespace OMA.Aux_mo_353918
open CategoryTheory OMA.S_mo_353918
universe u v

section
variable {C : Type u} [Category.{v} C] {I : Type}
    {X : I → GroupoidStack C} {Y Z : GroupoidStack C}
    (f : ∀ i, StackMorphism (X i) Z) (g : StackMorphism Y Z)
    {T : C} (D : DisjointDecomp C I T)

theorem local_comm
    (p q : ∀ i : I, TwoFiberProd ((f i).app (D.part i)) (g.app (D.part i)))
    (a : ∀ i, (p i).fst ⟶ (q i).fst) (b : ∀ i, (p i).snd ⟶ (q i).snd)
    (h : (lmbDesc f T).map (Sigma.SigmaHom.mk a) ≫ (stackComparisonIso f g D q).hom =
      (stackComparisonIso f g D p).hom ≫ (g.app T).map ((Y.restrictFunctor D).inv.map b)) :
    ∀ i, ((f i).app (D.part i)).map (a i) ≫ (q i).iso.hom =
      (p i).iso.hom ≫ (g.app (D.part i)).map (b i) := by
  let yp := (Y.restrictFunctor D).inv.obj (fun j => (p j).snd)
  let yq := (Y.restrictFunctor D).inv.obj (fun j => (q j).snd)
  let yb : yp ⟶ yq := (Y.restrictFunctor D).inv.map b
  let mf : (fun i => ((f i).app (D.part i)).obj (p i).fst) ⟶
      (fun i => ((f i).app (D.part i)).obj (q i).fst) :=
    fun i => ((f i).app (D.part i)).map (a i)
  let mp : (fun i => ((f i).app (D.part i)).obj (p i).fst) ⟶
      (Z.restrictFunctor D).obj ((g.app T).obj yp) :=
    fun i => (p i).iso.hom ≫
      (g.app (D.part i)).map (stackCounitInv Y D (fun j => (p j).snd) i) ≫
      (g.comm (D.incl i)).hom.app yp
  let mq : (fun i => ((f i).app (D.part i)).obj (q i).fst) ⟶
      (Z.restrictFunctor D).obj ((g.app T).obj yq) :=
    fun i => (q i).iso.hom ≫
      (g.app (D.part i)).map (stackCounitInv Y D (fun j => (q j).snd) i) ≫
      (g.comm (D.incl i)).hom.app yq
  have hunit : (Z.restrictFunctor D).inv.map ((Z.restrictFunctor D).map ((g.app T).map yb)) ≫
      (stackUnitInvIso Z D ((g.app T).obj yq)).hom =
      (stackUnitInvIso Z D ((g.app T).obj yp)).hom ≫ (g.app T).map yb :=
    (Z.restrictFunctor D).asEquivalence.unitIso.inv.naturality ((g.app T).map yb)
  change (Z.restrictFunctor D).inv.map mf ≫
      ((Z.restrictFunctor D).inv.map mq ≫ (stackUnitInvIso Z D ((g.app T).obj yq)).hom) =
    ((Z.restrictFunctor D).inv.map mp ≫ (stackUnitInvIso Z D ((g.app T).obj yp)).hom) ≫
      (g.app T).map yb at h
  rw [Category.assoc, ← hunit, ← Category.assoc, ← Category.assoc,
    ← (Z.restrictFunctor D).inv.map_comp, ← (Z.restrictFunctor D).inv.map_comp] at h
  have hmid : mf ≫ mq = mp ≫ (Z.restrictFunctor D).map ((g.app T).map yb) :=
    (Z.restrictFunctor D).inv.map_injective ((cancel_mono _).mp h)
  intro i
  have hi := congrFun hmid i
  change ((f i).app (D.part i)).map (a i) ≫
      ((q i).iso.hom ≫
        (g.app (D.part i)).map (stackCounitInv Y D (fun j => (q j).snd) i) ≫
        (g.comm (D.incl i)).hom.app yq) =
    ((p i).iso.hom ≫
      (g.app (D.part i)).map (stackCounitInv Y D (fun j => (p j).snd) i) ≫
      (g.comm (D.incl i)).hom.app yp) ≫
    (Z.pull (D.incl i)).map ((g.app T).map yb) at hi
  have hcY : b i ≫ stackCounitInv Y D (fun j => (q j).snd) i =
      stackCounitInv Y D (fun j => (p j).snd) i ≫ (Y.pull (D.incl i)).map yb :=
    congrFun ((Y.restrictFunctor D).asEquivalence.counitIso.inv.naturality b) i
  have hg : (g.app (D.part i)).map ((Y.pull (D.incl i)).map yb) ≫
      (g.comm (D.incl i)).hom.app yq =
      (g.comm (D.incl i)).hom.app yp ≫ (Z.pull (D.incl i)).map ((g.app T).map yb) :=
    (g.comm (D.incl i)).hom.naturality yb
  have hc : (g.app (D.part i)).map (stackCounitInv Y D (fun j => (p j).snd) i) ≫
      (g.app (D.part i)).map ((Y.pull (D.incl i)).map yb) =
      (g.app (D.part i)).map (b i) ≫
      (g.app (D.part i)).map (stackCounitInv Y D (fun j => (q j).snd) i) := by
    rw [← Functor.map_comp, ← hcY, Functor.map_comp]
  simp only [Category.assoc] at hi
  rw [← hg, ← Category.assoc ((g.app (D.part i)).map (stackCounitInv Y D (fun j => (p j).snd) i)),
    hc, Category.assoc] at hi
  rw [← Category.assoc ((f i).app (D.part i) |>.map (a i)),
    ← Category.assoc ((p i).iso.hom)] at hi
  exact (cancel_mono _).mp hi

end
end OMA.Aux_mo_353918

namespace OMA.Aux_mo_353918
open CategoryTheory OMA.S_mo_353918
universe u v

def fiberIso {A B C : Type*} [Category A] [Category B] [Category C]
    {F : A ⥤ C} {G : B ⥤ C} {P Q : TwoFiberProd F G}
    (a : P.fst ≅ Q.fst) (b : P.snd ≅ Q.snd)
    (h : F.map a.hom ≫ Q.iso.hom = P.iso.hom ≫ G.map b.hom) : P ≅ Q where
  hom := ⟨a.hom, b.hom, h⟩
  inv := ⟨a.inv, b.inv, by
    apply (cancel_mono (G.map b.hom)).mp
    rw [Category.assoc, Category.assoc, ← G.map_comp, b.inv_hom_id, G.map_id, Category.comp_id,
        ← h, ← Category.assoc, ← F.map_comp, a.inv_hom_id,
        F.map_id, Category.id_comp]⟩
  hom_inv_id := hom_ext a.hom_inv_id b.hom_inv_id
  inv_hom_id := hom_ext a.inv_hom_id b.inv_hom_id

section
variable {C : Type u} [Category.{v} C] {I : Type}
    {X : I → GroupoidStack C} {Y Z : GroupoidStack C}
    (f : ∀ i, StackMorphism (X i) Z) (g : StackMorphism Y Z) (T : C)

theorem stack_faithful : (stackComparison f g T).Faithful := by
  constructor
  intro P Q a b h
  change Sigma.SigmaHom P Q at a b
  cases a with
  | mk a =>
    cases b with
    | mk b =>
      congr 1
      funext i
      apply hom_ext
      · have h' := congrArg TwoFiberProd.Hom.fst h
        have hh := (Sigma.incl _).map_injective h'
        exact congrFun hh i
      · have h' := congrArg TwoFiberProd.Hom.snd h
        have hh := (Y.restrictFunctor _).inv.map_injective h'
        exact congrFun hh i

theorem stack_full : (stackComparison f g T).Full := by
  constructor
  rintro ⟨D,p⟩ ⟨E,q⟩ h
  change TwoFiberProd.Hom _ _ at h
  cases h with
  | mk a b comm =>
    change Sigma.SigmaHom (⟨D,fun i => (p i).fst⟩ : LMBDisjointUnionFiber X T)
      ⟨E,fun i => (q i).fst⟩ at a
    cases a with
    | mk a =>
      let bb := (Y.restrictFunctor D).inv.preimage b
      have hb : (Y.restrictFunctor D).inv.map bb = b := Functor.map_preimage _ _
      have hc := local_comm f g D p q a bb (by rw [hb]; exact comm)
      refine ⟨Sigma.SigmaHom.mk (fun i => ⟨a i, bb i, hc i⟩), ?_⟩
      apply hom_ext
      · rfl
      · exact hb

theorem stack_essSurj : (stackComparison f g T).EssSurj := by
  constructor
  rintro ⟨⟨D,x⟩,y,e⟩
  let yy := (Y.restrictFunctor D).obj y
  let y' := (Y.restrictFunctor D).inv.obj yy
  let b : y' ≅ y := stackUnitInvIso Y D y
  let u := stackUnitInvIso Z D ((g.app T).obj y')
  let k : (fun i => ((f i).app (D.part i)).obj (x i)) ⟶
      (Z.restrictFunctor D).obj ((g.app T).obj y') :=
    (Z.restrictFunctor D).inv.preimage (e.hom ≫ (g.app T).map b.inv ≫ u.inv)
  have hk := (Z.restrictFunctor D).inv.map_preimage (e.hom ≫ (g.app T).map b.inv ≫ u.inv)
  let p : ∀ i, TwoFiberProd ((f i).app (D.part i)) (g.app (D.part i)) :=
    fun i => ⟨x i, yy i, asIso (k i ≫ (g.comm (D.incl i)).inv.app y' ≫
      (g.app (D.part i)).map (stackCounitHom Y D yy i))⟩
  refine ⟨⟨D,p⟩, ⟨fiberIso (Iso.refl _) b ?_⟩⟩
  have hp : (fun i => (p i).iso.hom ≫
      (g.app (D.part i)).map (stackCounitInv Y D yy i) ≫
      (g.comm (D.incl i)).hom.app y') = k := by
    funext i
    have hc : stackCounitHom Y D yy i ≫ stackCounitInv Y D yy i = 𝟙 _ :=
      congrFun ((Y.restrictFunctor D).asEquivalence.counitIso.hom_inv_id_app yy) i
    have hg : (g.comm (D.incl i)).inv.app y' ≫ (g.comm (D.incl i)).hom.app y' = 𝟙 _ :=
      (g.comm (D.incl i)).inv_hom_id_app y'
    let ki : ((f i).app (D.part i)).obj (x i) ⟶ (g.app T ⋙ Z.pull (D.incl i)).obj y' := k i
    change (ki ≫ (g.comm (D.incl i)).inv.app y' ≫
      (g.app (D.part i)).map (stackCounitHom Y D yy i)) ≫
      (g.app (D.part i)).map (stackCounitInv Y D yy i) ≫
      (g.comm (D.incl i)).hom.app y' = ki
    simp only [Category.assoc]
    rw [← Category.assoc ((g.app (D.part i)).map (stackCounitHom Y D yy i)),
      ← Functor.map_comp, hc, CategoryTheory.Functor.map_id, Category.id_comp, hg, Category.comp_id]
  change (lmbDesc f T).map (𝟙 ⟨D,x⟩) ≫ e.hom =
    ((Z.restrictFunctor D).inv.map
      (fun i => (p i).iso.hom ≫ (g.app (D.part i)).map (stackCounitInv Y D yy i) ≫
        (g.comm (D.incl i)).hom.app y') ≫ u.hom) ≫ (g.app T).map b.hom
  rw [(lmbDesc f T).map_id, Category.id_comp]
  erw [hp]
  change (Z.restrictFunctor D).inv.map k = _ at hk
  erw [hk]
  let eh : (Z.restrictFunctor D).inv.obj (fun i => ((f i).app (D.part i)).obj (x i)) ⟶
      (g.app T).obj y := e.hom
  change eh = ((eh ≫ (g.app T).map b.inv ≫ u.inv) ≫ u.hom) ≫ (g.app T).map b.hom
  rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      ← (g.app T).map_comp, b.inv_hom_id, (g.app T).map_id, Category.comp_id]

theorem stack_equiv : (stackComparison f g T).IsEquivalence :=
  ⟨stack_faithful f g T, stack_full f g T, stack_essSurj f g T⟩

end
end OMA.Aux_mo_353918

open OMA.Aux_mo_353918 in
theorem OMA.solution : type_of% @OMA.S_mo_353918.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro I X inst Y Z instY instZ f g
    exact pointwise f g
  · intro C inst I X Y Z f g T
    exact stack_equiv f g T
  · refine ⟨cStack (ZMod 2), cStack (ZMod 3), cStack (ZMod 6),
      cMap (ZMod 2) (ZMod 6), cMap (ZMod 3) (ZMod 6), cMap (ZMod 2) (ZMod 6),
      ?_, ?_, ?_, ?_⟩
    · intro T
      rfl
    · intro T
      rfl
    · intro T
      rfl
    · intro T
      apply stack_equiv
