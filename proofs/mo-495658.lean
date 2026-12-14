import OMAStatements.S_mo_495658

open CategoryTheory CategoryTheory.Pseudofunctor Opposite Category
open CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Limits
open OMA.S_mo_495658
namespace Mo495658
universe v w

section
variable {A B T X : Type*} [Category A] [Category B] [Category T] [Category X]
variable (U : X ⥤ A) (V : X ⥤ B) (L : A ⥤ T) (R : B ⥤ T) (e : U ⋙ L ≅ V ⋙ R)

def obCriterion : Prop :=
  ∀ (x : A) (z : B) (f : L.obj x ⟶ R.obj z), IsIso f →
    ∃ (y : X) (j : U.obj y ≅ x) (i : V.obj y ≅ z),
      L.map j.hom ≫ f = e.hom.app y ≫ R.map i.hom

def homCriterion : Prop :=
  ∀ (y₁ y₂ : X) (h : U.obj y₁ ⟶ U.obj y₂) (k : V.obj y₁ ⟶ V.obj y₂),
    L.map h ≫ e.hom.app y₂ = e.hom.app y₁ ≫ R.map k →
      ∃! l : y₁ ⟶ y₂, U.map l = h ∧ V.map l = k

def obFib : Prop :=
  ∀ (x : A) (z : B) (f : L.obj x ⟶ R.obj z), IsIso f →
    ∃ (y : X) (t : x ⟶ U.obj y) (i : V.obj y ≅ z),
      IsIso t ∧ L.map t ≫ e.hom.app y ≫ R.map i.hom = f

def homFib : Prop :=
  ∀ (x₁ x₂ : A) (y₁ y₂ : X) (t₁ : x₁ ⟶ U.obj y₁) (t₂ : x₂ ⟶ U.obj y₂)
    (h : x₁ ⟶ x₂) (k : V.obj y₁ ⟶ V.obj y₂), IsIso t₁ → IsIso t₂ →
    L.map h ≫ L.map t₂ ≫ e.hom.app y₂ = L.map t₁ ≫ e.hom.app y₁ ≫ R.map k →
      ∃! l : y₁ ⟶ y₂, h ≫ t₂ = t₁ ≫ U.map l ∧ V.map l = k

lemma ob_iff : obCriterion U V L R e ↔ obFib U V L R e := by
  constructor
  · intro h x z f hf
    obtain ⟨y,j,i,w⟩ := h x z f hf
    refine ⟨y,j.inv,i,inferInstance,?_⟩
    calc
      _ = L.map j.inv ≫ L.map j.hom ≫ f := by rw [w]
      _ = f := by simp [← L.map_comp_assoc]
  · intro h x z f hf
    obtain ⟨y,t,i,ht,w⟩ := h x z f hf
    let j := asIso t
    refine ⟨y,j.symm,i,?_⟩
    change L.map j.inv ≫ f = _
    rw [← w]
    change L.map j.inv ≫ L.map j.hom ≫ _ = _
    simp [← L.map_comp_assoc]

lemma hom_iff : homCriterion U V L R e ↔ homFib U V L R e := by
  constructor
  · intro H x₁ x₂ y₁ y₂ t₁ t₂ h k ht₁ ht₂ w
    let j := asIso t₁
    let g := j.inv ≫ h ≫ t₂
    have w' : L.map g ≫ e.hom.app y₂ = e.hom.app y₁ ≫ R.map k := by
      simp only [CategoryTheory.Functor.map_comp, g, assoc, w]
      change L.map j.inv ≫ L.map j.hom ≫ _ = _
      simp [← L.map_comp_assoc]
    obtain ⟨l, hl, hu⟩ := H y₁ y₂ g k w'
    have eq (f : y₁ ⟶ y₂) : U.map f = g ↔ h ≫ t₂ = t₁ ≫ U.map f := by
      change U.map f = j.inv ≫ h ≫ t₂ ↔ h ≫ t₂ = j.hom ≫ U.map f
      constructor
      · intro p
        simp [p]
      · intro p
        rw [p]
        simp
    exact ⟨l, ⟨(eq l).mp hl.1,hl.2⟩, fun f hf => hu f ⟨(eq f).mpr hf.1,hf.2⟩⟩
  · intro H y₁ y₂ h k w
    simpa only [CategoryTheory.Functor.map_id, id_comp, comp_id, eq_comm] using
      H (U.obj y₁) (U.obj y₂) y₁ y₂ (𝟙 _) (𝟙 _) h k inferInstance inferInstance (by simpa using w)

lemma commaCriterion : (isoCommaComparison U V L R e).IsEquivalence ↔
    obFib U V L R e ∧ homFib U V L R e := by
  rw [← ob_iff, ← hom_iff]
  let K := isoCommaComparison U V L R e
  let J : IsoComma L R ⥤ Comma L R := ObjectProperty.ι _
  constructor
  · intro hK
    have hK' : K.IsEquivalence := hK
    constructor
    · intro x z f hf
      let W : IsoComma L R := ⟨⟨x,z,f⟩,hf⟩
      obtain ⟨y, ⟨i⟩⟩ := CategoryTheory.Functor.EssSurj.mem_essImage (F := K) W
      let i' := J.mapIso i
      exact ⟨y, (Comma.fst L R).mapIso i', (Comma.snd L R).mapIso i', i'.hom.w⟩
    · intro y₁ y₂ h k w
      let g : K.obj y₁ ⟶ K.obj y₂ := ⟨⟨h,k,w⟩⟩
      obtain ⟨l, hl⟩ := K.map_surjective g
      have H (l' : y₁ ⟶ y₂) (e' : K.map l' = g) : U.map l' = h ∧ V.map l' = k :=
        ⟨congrArg (fun t => t.hom.left) e', congrArg (fun t => t.hom.right) e'⟩
      refine ⟨l,H l hl,?_⟩
      intro l' hl'
      apply K.map_injective
      rw [hl]
      exact ObjectProperty.hom_ext _ (CommaMorphism.ext hl'.1 hl'.2)
  · rintro ⟨ho,hm⟩
    have hfull : K.Full := ⟨by
      intro y₁ y₂ f
      obtain ⟨l, hl, _⟩ := hm y₁ y₂ f.hom.left f.hom.right f.hom.w
      exact ⟨l, ObjectProperty.hom_ext _ (CommaMorphism.ext hl.1 hl.2)⟩⟩
    have hfaith : K.Faithful := ⟨by
      intro y₁ y₂ l l' h
      let f := (K.map l).hom
      obtain ⟨k, _, hk⟩ := hm y₁ y₂ f.left f.right f.w
      exact (hk l ⟨rfl,rfl⟩).trans (hk l' ⟨congrArg (fun t => t.hom.left) h.symm,
        congrArg (fun t => t.hom.right) h.symm⟩).symm⟩
    have hess : K.EssSurj := ⟨by
      rintro ⟨⟨x,z,f⟩,hf⟩
      obtain ⟨y,j,i,w⟩ := ho x z f hf
      exact ⟨y, ⟨(CategoryTheory.Functor.FullyFaithful.ofFullyFaithful J).preimageIso (Comma.isoMk j i w)⟩⟩⟩
    exact { faithful := hfaith, full := hfull, essSurj := hess }
end

section
open CategoryTheory.Functor
variable {S : Type*} [Category S] {F G : Pseudofunctor (LocallyDiscrete Sᵒᵖ) Cat.{v,w}}
abbrev Fib (F : Pseudofunctor (LocallyDiscrete Sᵒᵖ) Cat.{v,w}) (c : S) := F.obj ⟨op c⟩
abbrev reidx (F : Pseudofunctor (LocallyDiscrete Sᵒᵖ) Cat.{v,w}) {c d : S} (u : c ⟶ d) := (F.map u.op.toLoc).toFunctor
abbrev point {c : S} (x : Fib F c) : F.CoGrothendieck := ⟨c,x⟩
abbrev edge {c d : S} (u : c ⟶ d) {x : Fib F c} {y : Fib F d}
    (t : x ⟶ (reidx F u).obj y) : point x ⟶ point y := ⟨u,t⟩
abbrev vert {c : S} {x y : Fib F c} (s : x ⟶ y) : point x ⟶ point y :=
  edge (𝟙 c) (s ≫ (F.mapId ⟨op c⟩).inv.toNatTrans.app y)

@[local simp] lemma map2eq {a b : LocallyDiscrete Sᵒᵖ} {f g : a ⟶ b} (h : f = g) :
    F.map₂ (eqToHom h) = eqToHom (congrArg F.map h) := by cases h; simp

lemma map_unit_cancel {c : S} {D : Type*} [Category D] (J : Fib F c ⥤ D)
    {x y : Fib F c} (s : x ⟶ y) :
    J.map (s ≫ (F.mapId ⟨op c⟩).inv.toNatTrans.app y) ≫
      J.map ((F.mapId ⟨op c⟩).hom.toNatTrans.app y) = J.map s := by
  let i := Cat.Hom.toNatIso (F.mapId ⟨op c⟩)
  change J.map (s ≫ i.inv.app y) ≫ J.map (i.hom.app y) = J.map s
  erw [← J.map_comp, assoc, i.inv_hom_id_app, comp_id]

lemma edge_left {c d : S} (u : c ⟶ d) {x x' : Fib F c} {y : Fib F d}
    (s : x ⟶ x') (t : x' ⟶ (reidx F u).obj y) :
    vert s ≫ edge u t = edge u (s ≫ t) := by
  have h : (vert s ≫ edge u t).fiber = s ≫ (𝟙 (point x') ≫ edge u t).fiber := assoc _ _ _
  refine CoGrothendieck.Hom.ext _ _ (id_comp u) (h.trans ?_)
  have H := CoGrothendieck.Hom.congr (id_comp (edge u t))
  exact (congrArg (fun b => s ≫ b) H).trans (assoc _ _ _).symm

lemma edge_right {c d : S} (u : c ⟶ d) {x : Fib F c} {y y' : Fib F d}
    (t : x ⟶ (reidx F u).obj y) (s : y ⟶ y') :
    edge u t ≫ vert s = edge u (t ≫ (reidx F u).map s) := by
  refine CoGrothendieck.Hom.ext _ _ (comp_id u) ?_
  simp only [categoryStruct_comp_fiber]
  dsimp only [edge, vert]
  simp [F.mapComp_id_left_inv_app, Bicategory.Strict.leftUnitor_eqToIso, assoc]
  erw [← assoc ((reidx F u).map _) ((reidx F u).map _), map_unit_cancel (reidx F u) s]

lemma map_edge (α : Pseudofunctor.StrongTrans F G) {c d : S} (u : c ⟶ d)
    {x : Fib F c} {y : Fib F d} (t : x ⟶ (reidx F u).obj y) :
    (CoGrothendieck.map α).map (edge u t) =
    edge u ((α.app ⟨op c⟩).toFunctor.map t ≫ (naturalityIso α u.op.toLoc).hom.app y) := rfl

lemma map_vert (α : Pseudofunctor.StrongTrans F G) {c : S} {x y : Fib F c} (t : x ⟶ y) :
    (CoGrothendieck.map α).map (vert t) = vert ((α.app ⟨op c⟩).toFunctor.map t) := by
  rw [show vert t = edge (𝟙 c) (t ≫ (F.mapId ⟨op c⟩).inv.toNatTrans.app y) from rfl, map_edge]
  congr 1
  simp [naturalityIso, Pseudofunctor.StrongTrans.naturality_id_hom_app, Cat.Hom.id_toFunctor]
  erw [← assoc ((α.app ⟨op c⟩).toFunctor.map _) ((α.app ⟨op c⟩).toFunctor.map _),
    map_unit_cancel (α.app ⟨op c⟩).toFunctor t]

lemma edge_inj {c d : S} {u : c ⟶ d} {x : Fib F c} {y : Fib F d}
    {t s : x ⟶ (reidx F u).obj y} (e : edge u t = edge u s) : t = s := by
  obtain ⟨_, h⟩ := (CoGrothendieck.Hom.ext_iff _ _).mp e
  simpa using h

lemma edge_exists {c d : S} {u : c ⟶ d} {x : Fib F c} {y : Fib F d}
    (f : point x ⟶ point y) (hf : (forget F).IsHomLift u f) : ∃ t, f = edge u t := by
  have hu : u = f.base := @CategoryTheory.IsHomLift.eq_of_isHomLift _ _ _ _ (forget F) (point x) (point y) u f hf
  subst u
  exact ⟨f.fiber, rfl⟩

lemma vert_lift {c : S} {x y : Fib F c} (t : x ⟶ y) :
    (forget F).IsHomLift (𝟙 c) (vert t) := CategoryTheory.IsHomLift.map (forget F) (vert t)

lemma vert_exists {c : S} {x y : Fib F c} (f : point x ⟶ point y)
    (hf : (forget F).IsHomLift (𝟙 c) f) : ∃ t, f = vert t := by
  obtain ⟨t,rfl⟩ := edge_exists f hf
  let i := Cat.Hom.toNatIso (F.mapId ⟨op c⟩)
  use t ≫ i.hom.app y
  congr 1
  change t = (t ≫ i.hom.app y) ≫ i.inv.app y
  erw [assoc, i.hom_inv_id_app, comp_id]

lemma vert_inj {c : S} {x y : Fib F c} {s t : x ⟶ y} (h : vert s = vert t) : s = t := by
  have e := edge_inj (u := 𝟙 c) h
  exact (cancel_mono ((F.mapId ⟨op c⟩).inv.toNatTrans.app y)).mp e

lemma vert_reflect {c : S} {x y : Fib F c} (s : x ⟶ y) [IsIso (vert s)] : IsIso s := by
  let i := asIso (vert s)
  have hi₀ : (forget F).IsHomLift (𝟙 c) i.hom := vert_lift s
  have hi : (forget F).IsHomLift (𝟙 c) i.inv := IsHomLift.lift_id_inv (forget F) c i
  obtain ⟨t,ht⟩ := vert_exists _ hi
  refine ⟨t, vert_inj ?_, vert_inj ?_⟩
  · change (ι F c).map (s ≫ t) = (ι F c).map (𝟙 x)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
    exact (congrArg (fun k => vert s ≫ k) ht.symm).trans i.hom_inv_id
  · change (ι F c).map (t ≫ s) = (ι F c).map (𝟙 y)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
    exact (congrArg (fun k => k ≫ vert s) ht.symm).trans i.inv_hom_id

lemma edge_cart {c d : S} (u : c ⟶ d) {x : Fib F c} {y : Fib F d}
    (t : x ⟶ (reidx F u).obj y) : (forget F).IsStronglyCartesian u (edge u t) ↔ IsIso t := by
  let f : point ((reidx F u).obj y) ⟶ point y := cartesianLift y u
  have hc : (forget F).IsStronglyCartesian u f := isStronglyCartesian_homCartesianLift y u
  have e : vert t ≫ f = edge u t := by
    simpa only [comp_id] using edge_left u t (𝟙 ((reidx F u).obj y))
  constructor
  · intro ht
    have w : u = (Iso.refl c).hom ≫ u := by simp
    let i := IsStronglyCartesian.domainIsoOfBaseIso (forget F) w f (edge u t)
    have eq : vert t = i.hom := by
      have hv : (forget F).IsHomLift (Iso.refl c).hom (vert t) := vert_lift t
      exact IsStronglyCartesian.map_uniq (forget F) u f w (edge u t) (vert t) e
    have hI : IsIso (vert t) := eq.symm ▸ i.isIso_hom
    exact vert_reflect t
  · intro ht
    have hv := vert_lift t
    have hI : IsIso (vert t) := (ι F c).map_isIso t
    have hi : (forget F).IsStronglyCartesian (𝟙 c) (vert t) := inferInstance
    have hh := @IsStronglyCartesian.comp _ _ _ _ (forget F) _ _ _ _ _ _ (𝟙 c) u (vert t) f hi hc
    rw [id_comp, e] at hh
    exact hh

abbrev ap (α : Pseudofunctor.StrongTrans F G) (c : S) := (α.app ⟨op c⟩).toFunctor
abbrev ni (α : Pseudofunctor.StrongTrans F G) {c d : S} (u : c ⟶ d) := naturalityIso α u.op.toLoc

abbrev obCG (α : Pseudofunctor.StrongTrans F G) {c d : S} (u : c ⟶ d) : Prop :=
  ∀ (x : F.CoGrothendieck) (z : G.CoGrothendieck) (f : (CoGrothendieck.map α).obj x ⟶ z),
      x.base = c → (forget G).IsStronglyCartesian u f →
      ∃ (y : F.CoGrothendieck) (g : x ⟶ y) (i : (CoGrothendieck.map α).obj y ≅ z),
        (forget F).IsStronglyCartesian u g ∧ (forget G).IsHomLift (𝟙 d) i.hom ∧
          (CoGrothendieck.map α).map g ≫ i.hom = f

lemma ob_transfer (α : Pseudofunctor.StrongTrans F G) {c d : S} (u : c ⟶ d) :
    obCG α u ↔ obFib (reidx F u) (ap α d) (ap α c) (reidx G u) (ni α u) := by
  constructor
  · intro H x z f hf
    obtain ⟨⟨dy,y⟩,g,i,hg,hi,w⟩ := H (point x) (point z) (edge u f) rfl ((edge_cart u f).mpr hf)
    have e : dy = d := IsHomLift.codomain_eq (forget F) u g
    subst dy
    have hl : (forget F).IsHomLift u g := inferInstance
    obtain ⟨t,rfl⟩ := edge_exists g hl
    obtain ⟨s,hs⟩ := vert_exists i.hom hi
    have hsI : IsIso (vert s) := hs ▸ i.isIso_hom
    have hsI' := vert_reflect s
    refine ⟨y,t,asIso s,(edge_cart u t).mp hg,?_⟩
    erw [hs, map_edge α u t, edge_right u ((ap α c).map t ≫ (ni α u).hom.app y) s] at w
    exact (assoc _ _ _).symm.trans (edge_inj w)
  · intro H
    rintro ⟨cx,x⟩ ⟨dz,z⟩ f hx hf
    change cx = c at hx
    subst cx
    have e : dz = d := IsHomLift.codomain_eq (forget G) u f
    subst dz
    have hl : (forget G).IsHomLift u f := inferInstance
    obtain ⟨t,rfl⟩ := edge_exists f hl
    obtain ⟨y,g,i,hg,w⟩ := H x z t ((edge_cart u t).mp hf)
    refine ⟨point y,edge u g,(ι G d).mapIso i,(edge_cart u g).mpr hg,vert_lift i.hom,?_⟩
    change (CoGrothendieck.map α).map (edge u g) ≫ vert i.hom = edge u t
    erw [map_edge α u g, edge_right u ((ap α c).map g ≫ (ni α u).hom.app y) i.hom]
    exact congrArg (fun b => edge u b) ((assoc _ _ _).trans w)

abbrev homCG (α : Pseudofunctor.StrongTrans F G) {c d : S} (u : c ⟶ d) : Prop :=
  ∀ (x₁ y₁ x₂ y₂ : F.CoGrothendieck) (f₁ : x₁ ⟶ y₁) (f₂ : x₂ ⟶ y₂)
      (h : x₁ ⟶ x₂) (k : (CoGrothendieck.map α).obj y₁ ⟶ (CoGrothendieck.map α).obj y₂),
    (forget F).IsStronglyCartesian u f₁ → (forget F).IsStronglyCartesian u f₂ →
    (forget F).IsHomLift (𝟙 c) h → (forget G).IsHomLift (𝟙 d) k →
    (CoGrothendieck.map α).map h ≫ (CoGrothendieck.map α).map f₂ =
      (CoGrothendieck.map α).map f₁ ≫ k →
    ∃! l : y₁ ⟶ y₂, (forget F).IsHomLift (𝟙 d) l ∧ h ≫ f₂ = f₁ ≫ l ∧ (CoGrothendieck.map α).map l = k

lemma square {c d : S} (u : c ⟶ d) {x₁ x₂ : Fib F c} {y₁ y₂ : Fib F d}
    (t₁ : x₁ ⟶ (reidx F u).obj y₁) (t₂ : x₂ ⟶ (reidx F u).obj y₂) (h : x₁ ⟶ x₂) (l : y₁ ⟶ y₂) :
    vert h ≫ edge u t₂ = edge u t₁ ≫ vert l ↔ h ≫ t₂ = t₁ ≫ (reidx F u).map l := by
  rw [edge_left u h t₂, edge_right u t₁ l]
  exact ⟨edge_inj, congrArg (fun b => edge u b)⟩

lemma image_square (α : Pseudofunctor.StrongTrans F G) {c d : S} (u : c ⟶ d)
    {x₁ x₂ : Fib F c} {y₁ y₂ : Fib F d} (t₁ : x₁ ⟶ (reidx F u).obj y₁)
    (t₂ : x₂ ⟶ (reidx F u).obj y₂) (h : x₁ ⟶ x₂) (k : (ap α d).obj y₁ ⟶ (ap α d).obj y₂) :
    (CoGrothendieck.map α).map (vert h) ≫ (CoGrothendieck.map α).map (edge u t₂) =
      (CoGrothendieck.map α).map (edge u t₁) ≫ vert k ↔
    (ap α c).map h ≫ (ap α c).map t₂ ≫ (ni α u).hom.app y₂ =
      (ap α c).map t₁ ≫ (ni α u).hom.app y₁ ≫ (reidx G u).map k := by
  erw [map_vert α h, map_edge α u t₂, map_edge α u t₁,
    square u ((ap α c).map t₁ ≫ (ni α u).hom.app y₁) ((ap α c).map t₂ ≫ (ni α u).hom.app y₂) ((ap α c).map h) k, assoc]

lemma image_vert_iff (α : Pseudofunctor.StrongTrans F G) {d : S} {y₁ y₂ : Fib F d}
    (l : y₁ ⟶ y₂) (k : (ap α d).obj y₁ ⟶ (ap α d).obj y₂) :
    (CoGrothendieck.map α).map (vert l) = vert k ↔ (ap α d).map l = k := by
  erw [map_vert α l]
  exact ⟨vert_inj, congrArg (fun b => vert b)⟩

lemma hom_transfer (α : Pseudofunctor.StrongTrans F G) {c d : S} (u : c ⟶ d) :
    homCG α u ↔ homFib (reidx F u) (ap α d) (ap α c) (reidx G u) (ni α u) := by
  constructor
  · intro H x₁ x₂ y₁ y₂ t₁ t₂ h k ht₁ ht₂ w
    obtain ⟨l,⟨hl,ws,wi⟩,hu⟩ := H (point x₁) (point y₁) (point x₂) (point y₂)
      (edge u t₁) (edge u t₂) (vert h) (vert k) ((edge_cart u t₁).mpr ht₁) ((edge_cart u t₂).mpr ht₂)
      (vert_lift h) (vert_lift k) ((image_square α u t₁ t₂ h k).mpr w)
    obtain ⟨l',rfl⟩ := vert_exists l hl
    refine ⟨l', ⟨(square u t₁ t₂ h l').mp ws,(image_vert_iff α l' k).mp wi⟩,?_⟩
    intro m hm
    exact vert_inj (hu (vert m) ⟨vert_lift m,(square u t₁ t₂ h m).mpr hm.1,(image_vert_iff α m k).mpr hm.2⟩)
  · intro H
    rintro ⟨cx₁,x₁⟩ ⟨dy₁,y₁⟩ ⟨cx₂,x₂⟩ ⟨dy₂,y₂⟩ f₁ f₂ h k hf₁ hf₂ hh hk w
    have ex₁ : cx₁ = c := IsHomLift.domain_eq (forget F) u f₁
    have ey₁ : dy₁ = d := IsHomLift.codomain_eq (forget F) u f₁
    have ex₂ : cx₂ = c := IsHomLift.domain_eq (forget F) u f₂
    have ey₂ : dy₂ = d := IsHomLift.codomain_eq (forget F) u f₂
    subst cx₁ dy₁ cx₂ dy₂
    have hl₁ : (forget F).IsHomLift u f₁ := inferInstance
    have hl₂ : (forget F).IsHomLift u f₂ := inferInstance
    obtain ⟨t₁,rfl⟩ := edge_exists f₁ hl₁
    obtain ⟨t₂,rfl⟩ := edge_exists f₂ hl₂
    obtain ⟨h',rfl⟩ := vert_exists h hh
    obtain ⟨k',rfl⟩ := vert_exists k hk
    obtain ⟨l,hl,hu⟩ := H x₁ x₂ y₁ y₂ t₁ t₂ h' k' ((edge_cart u t₁).mp hf₁)
      ((edge_cart u t₂).mp hf₂) ((image_square α u t₁ t₂ h' k').mp w)
    refine ⟨vert l, ⟨vert_lift l,(square u t₁ t₂ h' l).mpr hl.1,(image_vert_iff α l k').mpr hl.2⟩,?_⟩
    intro m hm
    obtain ⟨m',rfl⟩ := vert_exists m hm.1
    exact congrArg (fun b => vert b) (hu m' ⟨(square u t₁ t₂ h' m').mp hm.2.1,(image_vert_iff α m' k').mp hm.2.2⟩)

lemma pseudo (α : Pseudofunctor.StrongTrans F G) : IsPseudocartesian α ↔
    HasCartesianArrowLifting (forget F) (forget G) (CoGrothendieck.map α) := by
  have localEq {c d : S} (u : c ⟶ d) :
      (isoCommaComparison (reidx F u) (ap α d) (ap α c) (reidx G u) (ni α u)).IsEquivalence ↔
        obCG α u ∧ homCG α u := by
    rw [ob_transfer α u, hom_transfer α u, commaCriterion]
  constructor
  · intro h c d u
    exact (localEq u).mp (h _ _ u.op.toLoc)
  · intro h
    rintro ⟨⟨d⟩⟩ ⟨⟨c⟩⟩ ⟨u⟩
    exact (localEq u.unop).mpr (h c d u.unop)
end

lemma typesPB {A B C D : Type w} {p : A ⟶ B} {q : A ⟶ C} {r : B ⟶ D} {s : C ⟶ D}
    (w : p ≫ r = q ≫ s) : IsPullback p q r s ↔
    ∀ b c, r b = s c → ∃! a, p a = b ∧ q a = c := by
  let K := PullbackCone.mk p q w
  constructor
  · intro h b c hc
    let hK : IsLimit K := h.isLimit
    let e := PullbackCone.IsLimit.equivPullbackObj hK
    let x : Types.PullbackObj r s := ⟨(b,c), hc⟩
    refine ⟨e.symm x, ⟨PullbackCone.IsLimit.equivPullbackObj_symm_apply_fst hK x,
      PullbackCone.IsLimit.equivPullbackObj_symm_apply_snd hK x⟩, ?_⟩
    intro y hy
    apply PullbackCone.IsLimit.type_ext hK
    · exact hy.1.trans (PullbackCone.IsLimit.equivPullbackObj_symm_apply_fst hK x).symm
    · exact hy.2.trans (PullbackCone.IsLimit.equivPullbackObj_symm_apply_snd hK x).symm
  · intro h
    refine ⟨⟨w⟩, ⟨K.isLimitEquivBijective.symm ?_⟩⟩
    constructor
    · intro x y e
      have ex := congrArg (fun t : Types.PullbackObj r s => t.val.1) e
      have ey := congrArg (fun t : Types.PullbackObj r s => t.val.2) e
      have hz := ConcreteCategory.congr_hom w y
      obtain ⟨a, _, ha⟩ := h (p y) (q y) hz
      exact (ha x ⟨ex, ey⟩).trans (ha y ⟨rfl,rfl⟩).symm
    · rintro ⟨⟨b,c⟩, hc⟩
      obtain ⟨a, ha, _⟩ := h b c hc
      exact ⟨a, Subtype.ext (Prod.ext ha.1 ha.2)⟩

abbrev elπ {S : Type*} [Category S] (P : S ⥤ Type w) : P.Elements ⥤ S where
  obj x := x.1
  map f := f.1

lemma liftPost {A B C : Type*} [Category A] [Category B] [Category C]
    (H : A ⥤ B) (J : B ⥤ C) {a b : A} {c d : B} (g : a ⟶ b) (f : c ⟶ d)
    (hg : H.IsHomLift f g) : (H ⋙ J).IsHomLift (J.map f) g := by
  cases hg
  exact IsHomLift.map (H ⋙ J) g

lemma elemLift {S : Type*} [Category S] {P Q : S ⥤ Type w} (β : P ⟶ Q)
    (a b : S) (u : a ⟶ b) (x : P.obj b) (z : Q.obj a)
    (hz : Q.map u z = β.app b x) :
    (∃! y : P.obj a, P.map u y = x ∧ β.app a y = z) ↔
    ∃! k : Σ y : P.Elementsᵒᵖ, op (P.elementsMk b x) ⟶ y,
      β.mapElements.op.IsHomLift
        (Quiver.Hom.op (⟨u, hz⟩ : Q.elementsMk a z ⟶ β.mapElements.obj (P.elementsMk b x))) k.2 := by
  let X := P.elementsMk b x
  let Z := Q.elementsMk a z
  let f : Z ⟶ β.mapElements.obj X := ⟨u,hz⟩
  let H := β.mapElements.op
  change (∃! y : P.obj a, P.map u y = x ∧ β.app a y = z) ↔
    ∃! k : Σ y : P.Elementsᵒᵖ, op X ⟶ y, H.IsHomLift (Quiver.Hom.op f) k.2
  have unpack (k : Σ y : P.Elementsᵒᵖ, op X ⟶ y) (hk : H.IsHomLift (Quiver.Hom.op f) k.2) :
      ∃ (y : P.obj a) (hy : P.map u y = x) (hy' : β.app a y = z),
        k = ⟨op (P.elementsMk a y), Quiver.Hom.op (⟨u, hy⟩ : P.elementsMk a y ⟶ X)⟩ := by
    rcases k with ⟨k,g⟩
    have e : k.unop.1 = a := congrArg (fun t : Q.Elementsᵒᵖ => t.unop.1)
      (IsHomLift.codomain_eq H (Quiver.Hom.op f) g)
    rcases k with ⟨⟨c,y⟩⟩
    change c = a at e
    subst c
    have e' : β.app a y = z := by
      have E : (⟨a, β.app a y⟩ : Σ j : S, Q.obj j) = ⟨a,z⟩ :=
        congrArg Opposite.unop (IsHomLift.codomain_eq H (Quiver.Hom.op f) g)
      exact eq_of_heq (Sigma.mk.inj_iff.mp E).2
    have B : (Quiver.Hom.unop g).1 = u := by
      have he := liftPost H (elπ Q).op g (Quiver.Hom.op f) hk
      have eq : u.op = (H ⋙ (elπ Q).op).map g :=
        @IsHomLift.eq_of_isHomLift _ _ _ _ (H ⋙ (elπ Q).op) (op X) (op (P.elementsMk a y)) u.op g he
      exact congrArg Quiver.Hom.unop eq.symm
    have hy : P.map u y = x := B ▸ (Quiver.Hom.unop g).2
    refine ⟨y, hy, e', ?_⟩
    congr 1
    exact Quiver.Hom.unop_inj (Subtype.ext B)
  have pack (y : P.obj a) (hy : P.map u y = x) (hy' : β.app a y = z) :
      H.IsHomLift (Quiver.Hom.op f) (Quiver.Hom.op (⟨u,hy⟩ : P.elementsMk a y ⟶ X)) := by
    subst z
    have eq : f = β.mapElements.map (⟨u,hy⟩ : P.elementsMk a y ⟶ X) := Subtype.ext rfl
    rw [eq]
    exact IsHomLift.map H _
  constructor
  · rintro ⟨y, hy, hu⟩
    refine ⟨⟨op (P.elementsMk a y), Quiver.Hom.op (⟨u,hy.1⟩ : P.elementsMk a y ⟶ X)⟩,
      pack y hy.1 hy.2, ?_⟩
    intro k hk
    obtain ⟨y', h₁, h₂, rfl⟩ := unpack k hk
    obtain rfl := hu y' ⟨h₁,h₂⟩
    rfl
  · rintro ⟨k, hk, hu⟩
    obtain ⟨y,h₁,h₂,rfl⟩ := unpack k hk
    refine ⟨y, ⟨h₁,h₂⟩, ?_⟩
    intro y' hy'
    have e := hu ⟨op (P.elementsMk a y'), Quiver.Hom.op (⟨u,hy'.1⟩ : P.elementsMk a y' ⟶ X)⟩
      (pack y' hy'.1 hy'.2)
    have E : (⟨a,y'⟩ : Σ j : S, P.obj j) = ⟨a,y⟩ := congrArg (fun t => t.1.unop) e
    exact eq_of_heq (Sigma.mk.inj_iff.mp E).2

lemma presheaf {S : Type*} [Category S] {P Q : Sᵒᵖ ⥤ Type w} (β : P ⟶ Q) :
    (∀ (a b : Sᵒᵖ) (u : a ⟶ b), IsPullback (P.map u) (β.app a) (β.app b) (Q.map u)) ↔
    IsDiscreteOpfibration (NatTrans.mapElements β).op := by
  simp only [typesPB (β.naturality _)]
  constructor
  · intro h
    rintro ⟨⟨b,x⟩⟩ ⟨⟨a,z⟩⟩ f
    exact (elemLift β a b f.unop.1 x z f.unop.2).mp (h a b f.unop.1 x z f.unop.2.symm)
  · intro h a b u x z hz
    exact (elemLift β a b u x z hz.symm).mpr
      (h (op (P.elementsMk b x)) (op (Q.elementsMk a z))
        (Quiver.Hom.op (⟨u,hz.symm⟩ : Q.elementsMk a z ⟶ β.mapElements.obj (P.elementsMk b x))))

end Mo495658

theorem OMA.solution : type_of% @OMA.S_mo_495658.main := by
  intro S _
  constructor
  · intro F G α
    exact Mo495658.pseudo α
  · dsimp only
    intro P Q β
    exact Mo495658.presheaf β