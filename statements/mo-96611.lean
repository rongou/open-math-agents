import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_96611

/-- A strict 2-category (enriched in Cat). -/
structure StrictTwoCat where
  Obj : Type
  Hom : Obj → Obj → Type
  Two : {a b : Obj} → Hom a b → Hom a b → Type
  id1 : (a : Obj) → Hom a a
  comp1 : {a b c : Obj} → Hom b c → Hom a b → Hom a c
  comp1_assoc : ∀ {a b c d : Obj} (h : Hom c d) (g : Hom b c) (f : Hom a b),
    comp1 (comp1 h g) f = comp1 h (comp1 g f)
  comp1_id_left : ∀ {a b : Obj} (f : Hom a b), comp1 (id1 b) f = f
  comp1_id_right : ∀ {a b : Obj} (f : Hom a b), comp1 f (id1 a) = f
  id2 : {a b : Obj} → (f : Hom a b) → Two f f
  vcomp : {a b : Obj} → {f g h : Hom a b} → Two g h → Two f g → Two f h
  vcomp_assoc : ∀ {a b : Obj} {f g h k : Hom a b}
    (γ : Two h k) (β : Two g h) (α : Two f g),
    vcomp (vcomp γ β) α = vcomp γ (vcomp β α)
  vcomp_id_left : ∀ {a b : Obj} {f g : Hom a b} (α : Two f g),
    vcomp (id2 g) α = α
  vcomp_id_right : ∀ {a b : Obj} {f g : Hom a b} (α : Two f g),
    vcomp α (id2 f) = α
  hcomp : {a b c : Obj} → {g g' : Hom b c} → {f f' : Hom a b} →
    Two g g' → Two f f' → Two (comp1 g f) (comp1 g' f')
  hcomp_id : ∀ {a b c : Obj} (g : Hom b c) (f : Hom a b),
    hcomp (id2 g) (id2 f) = id2 (comp1 g f)
  interchange : ∀ {a b c : Obj} {g g' g'' : Hom b c} {f f' f'' : Hom a b}
    (β' : Two g' g'') (β : Two g g') (α' : Two f' f'') (α : Two f f'),
    hcomp (vcomp β' β) (vcomp α' α) = vcomp (hcomp β' α') (hcomp β α)
  hcomp_assoc : ∀ {a b c d : Obj}
    {h h' : Hom c d} {g g' : Hom b c} {f f' : Hom a b}
    (γ : Two h h') (β : Two g g') (α : Two f f'),
    Eq.ndrec (motive := fun x => Two x (comp1 h' (comp1 g' f')))
      (Eq.ndrec (motive := fun y => Two (comp1 (comp1 h g) f) y)
        (hcomp (hcomp γ β) α) (comp1_assoc h' g' f'))
      (comp1_assoc h g f) =
    hcomp γ (hcomp β α)
  hcomp_id_left : ∀ {a b : Obj} {f f' : Hom a b} (α : Two f f'),
    Eq.ndrec (motive := fun x => Two x f')
      (Eq.ndrec (motive := fun y => Two (comp1 (id1 b) f) y)
        (hcomp (id2 (id1 b)) α) (comp1_id_left f'))
      (comp1_id_left f) = α
  hcomp_id_right : ∀ {a b : Obj} {f f' : Hom a b} (α : Two f f'),
    Eq.ndrec (motive := fun x => Two x f')
      (Eq.ndrec (motive := fun y => Two (comp1 f (id1 a)) y)
        (hcomp α (id2 (id1 a))) (comp1_id_right f'))
      (comp1_id_right f) = α

/-- Transport a 2-morphism along equalities of its source and target 1-morphisms. -/
def castTwo {C : StrictTwoCat} {a b : C.Obj} {f f' g g' : C.Hom a b}
    (hf : f = f') (hg : g = g') (α : C.Two f g) : C.Two f' g' :=
  Eq.ndrec (motive := fun x => C.Two x g')
    (Eq.ndrec (motive := fun y => C.Two f y) α hg) hf

/-- An invertible 2-morphism (2-isomorphism) in a strict 2-category. -/
structure TwoIso (C : StrictTwoCat) {a b : C.Obj} (f g : C.Hom a b) where
  hom : C.Two f g
  inv : C.Two g f
  inv_hom : C.vcomp inv hom = C.id2 f
  hom_inv : C.vcomp hom inv = C.id2 g

/-- An internal equivalence between two objects of a strict 2-category. -/
structure InternalEquiv (C : StrictTwoCat) (a b : C.Obj) where
  toFun : C.Hom a b
  invFun : C.Hom b a
  unit : TwoIso C (C.id1 a) (C.comp1 invFun toFun)
  counit : TwoIso C (C.comp1 toFun invFun) (C.id1 b)

/-- A strict 2-functor between strict 2-categories. -/
structure StrictTwoFunctor (C D : StrictTwoCat) where
  obj : C.Obj → D.Obj
  map1 : {a b : C.Obj} → C.Hom a b → D.Hom (obj a) (obj b)
  map2 : {a b : C.Obj} → {f g : C.Hom a b} → C.Two f g → D.Two (map1 f) (map1 g)
  map1_id : ∀ (a : C.Obj), map1 (C.id1 a) = D.id1 (obj a)
  map1_comp : ∀ {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b),
    map1 (C.comp1 g f) = D.comp1 (map1 g) (map1 f)
  map2_id : ∀ {a b : C.Obj} (f : C.Hom a b), map2 (C.id2 f) = D.id2 (map1 f)
  map2_vcomp : ∀ {a b : C.Obj} {f g h : C.Hom a b} (β : C.Two g h) (α : C.Two f g),
    map2 (C.vcomp β α) = D.vcomp (map2 β) (map2 α)
  map2_hcomp : ∀ {a b c : C.Obj} {g g' : C.Hom b c} {f f' : C.Hom a b}
    (β : C.Two g g') (α : C.Two f f'),
    castTwo (map1_comp g f) (map1_comp g' f') (map2 (C.hcomp β α)) =
      D.hcomp (map2 β) (map2 α)

/-- A pseudofunctor between strict 2-categories. -/
structure Pseudofunctor (C D : StrictTwoCat) where
  obj : C.Obj → D.Obj
  map1 : {a b : C.Obj} → C.Hom a b → D.Hom (obj a) (obj b)
  map2 : {a b : C.Obj} → {f g : C.Hom a b} → C.Two f g → D.Two (map1 f) (map1 g)
  map2_id : ∀ {a b : C.Obj} (f : C.Hom a b), map2 (C.id2 f) = D.id2 (map1 f)
  map2_vcomp : ∀ {a b : C.Obj} {f g h : C.Hom a b} (β : C.Two g h) (α : C.Two f g),
    map2 (C.vcomp β α) = D.vcomp (map2 β) (map2 α)
  unitor : (a : C.Obj) → TwoIso D (D.id1 (obj a)) (map1 (C.id1 a))
  compositor : {a b c : C.Obj} → (g : C.Hom b c) → (f : C.Hom a b) →
    TwoIso D (D.comp1 (map1 g) (map1 f)) (map1 (C.comp1 g f))
  compositor_nat : ∀ {a b c : C.Obj} {g g' : C.Hom b c} {f f' : C.Hom a b}
    (β : C.Two g g') (α : C.Two f f'),
    D.vcomp (map2 (C.hcomp β α)) (compositor g f).hom =
      D.vcomp (compositor g' f').hom (D.hcomp (map2 β) (map2 α))
  assoc : ∀ {a b c d : C.Obj} (h : C.Hom c d) (g : C.Hom b c) (f : C.Hom a b),
    D.vcomp (castTwo rfl (congrArg map1 (C.comp1_assoc h g f)) (compositor (C.comp1 h g) f).hom)
      (D.hcomp (compositor h g).hom (D.id2 (map1 f))) =
    D.vcomp (compositor h (C.comp1 g f)).hom
      (castTwo (D.comp1_assoc (map1 h) (map1 g) (map1 f)).symm rfl
        (D.hcomp (D.id2 (map1 h)) (compositor g f).hom))
  left_unit : ∀ {a b : C.Obj} (f : C.Hom a b),
    D.vcomp (castTwo rfl (congrArg map1 (C.comp1_id_left f)) (compositor (C.id1 b) f).hom)
      (D.hcomp (unitor b).hom (D.id2 (map1 f))) =
    castTwo (D.comp1_id_left (map1 f)).symm rfl (D.id2 (map1 f))
  right_unit : ∀ {a b : C.Obj} (f : C.Hom a b),
    D.vcomp (castTwo rfl (congrArg map1 (C.comp1_id_right f)) (compositor f (C.id1 a)).hom)
      (D.hcomp (D.id2 (map1 f)) (unitor a).hom) =
    castTwo (D.comp1_id_right (map1 f)).symm rfl (D.id2 (map1 f))

/-- A lax natural transformation between pseudofunctors into a strict 2-category. -/
structure LaxNatTrans {C D : StrictTwoCat} (F G : Pseudofunctor C D) where
  app : (a : C.Obj) → D.Hom (F.obj a) (G.obj a)
  nat : {a b : C.Obj} → (f : C.Hom a b) →
    D.Two (D.comp1 (G.map1 f) (app a)) (D.comp1 (app b) (F.map1 f))
  nat_two : ∀ {a b : C.Obj} {f g : C.Hom a b} (α : C.Two f g),
    D.vcomp (D.hcomp (D.id2 (app b)) (F.map2 α)) (nat f) =
      D.vcomp (nat g) (D.hcomp (G.map2 α) (D.id2 (app a)))
  nat_id : ∀ (a : C.Obj),
    D.vcomp (nat (C.id1 a)) (D.hcomp (G.unitor a).hom (D.id2 (app a))) =
      D.vcomp (D.hcomp (D.id2 (app a)) (F.unitor a).hom)
        (castTwo (D.comp1_id_left (app a)).symm (D.comp1_id_right (app a)).symm (D.id2 (app a)))
  nat_comp : ∀ {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b),
    D.vcomp (nat (C.comp1 g f)) (D.hcomp (G.compositor g f).hom (D.id2 (app a))) =
      D.vcomp (D.hcomp (D.id2 (app c)) (F.compositor g f).hom)
        (D.vcomp
          (castTwo (D.comp1_assoc (G.map1 g) (app b) (F.map1 f))
            (D.comp1_assoc (app c) (F.map1 g) (F.map1 f))
            (D.hcomp (nat g) (D.id2 (F.map1 f))))
          (castTwo (D.comp1_assoc (G.map1 g) (G.map1 f) (app a)).symm rfl
            (D.hcomp (D.id2 (G.map1 g)) (nat f))))

/-- A pseudonatural transformation is a lax natural transformation with invertible 2-cell components. -/
structure PseudoNatTrans {C D : StrictTwoCat} (F G : Pseudofunctor C D) extends LaxNatTrans F G where
  nat_inv : {a b : C.Obj} → (f : C.Hom a b) →
    D.Two (D.comp1 (app b) (F.map1 f)) (D.comp1 (G.map1 f) (app a))
  nat_inv_left : ∀ {a b : C.Obj} (f : C.Hom a b),
    D.vcomp (nat_inv f) (nat f) = D.id2 (D.comp1 (G.map1 f) (app a))
  nat_inv_right : ∀ {a b : C.Obj} (f : C.Hom a b),
    D.vcomp (nat f) (nat_inv f) = D.id2 (D.comp1 (app b) (F.map1 f))

/-- A modification between lax natural transformations. -/
structure Modification {C D : StrictTwoCat} {F G : Pseudofunctor C D}
    (η θ : LaxNatTrans F G) where
  app : (a : C.Obj) → D.Two (η.app a) (θ.app a)
  naturality : ∀ {a b : C.Obj} (f : C.Hom a b),
    D.vcomp (D.hcomp (app b) (D.id2 (F.map1 f))) (η.nat f) =
      D.vcomp (θ.nat f) (D.hcomp (D.id2 (G.map1 f)) (app a))

/-- View a strict 2-functor as a pseudofunctor with identity unitors and compositors. -/
def strictToPseudo {C D : StrictTwoCat} (F : StrictTwoFunctor C D) : Pseudofunctor C D where
  obj := F.obj
  map1 := F.map1
  map2 := F.map2
  map2_id := F.map2_id
  map2_vcomp := F.map2_vcomp
  unitor := fun a =>
    { hom := castTwo rfl (F.map1_id a).symm (D.id2 (D.id1 (F.obj a)))
      inv := castTwo (F.map1_id a).symm rfl (D.id2 (D.id1 (F.obj a)))
      inv_hom := by
        generalize F.map1_id a = h
        generalize F.map1 (C.id1 a) = m at h ⊢
        cases h; exact D.vcomp_id_left _
      hom_inv := by
        generalize F.map1_id a = h
        generalize F.map1 (C.id1 a) = m at h ⊢
        cases h; exact D.vcomp_id_left _ }
  compositor := fun g f =>
    { hom := castTwo rfl (F.map1_comp g f).symm (D.id2 (D.comp1 (F.map1 g) (F.map1 f)))
      inv := castTwo (F.map1_comp g f).symm rfl (D.id2 (D.comp1 (F.map1 g) (F.map1 f)))
      inv_hom := by
        generalize F.map1_comp g f = h
        generalize F.map1 (C.comp1 g f) = m at h ⊢
        cases h; exact D.vcomp_id_left _
      hom_inv := by
        generalize F.map1_comp g f = h
        generalize F.map1 (C.comp1 g f) = m at h ⊢
        cases h; exact D.vcomp_id_left _ }
  compositor_nat := fun {a b c g g' f f'} β α => by
    have h1 := F.map2_hcomp β α
    generalize F.map1_comp g f = hgf at h1 ⊢
    generalize F.map1_comp g' f' = hgf' at h1 ⊢
    generalize F.map2 (C.hcomp β α) = m at h1 ⊢
    generalize F.map1 (C.comp1 g f) = x1 at hgf m h1 ⊢
    generalize F.map1 (C.comp1 g' f') = x2 at hgf' m h1 ⊢
    cases hgf; cases hgf'
    simp only [castTwo] at h1 ⊢
    rw [D.vcomp_id_right, D.vcomp_id_left]
    exact h1
  assoc := fun h g f => by
    generalize congrArg F.map1 (C.comp1_assoc h g f) = e5
    generalize F.map1_comp (C.comp1 h g) f = e1
    generalize F.map1_comp h g = e2
    generalize F.map1_comp h (C.comp1 g f) = e3
    generalize F.map1_comp g f = e4
    generalize D.comp1_assoc (F.map1 h) (F.map1 g) (F.map1 f) = e6
    generalize F.map1 (C.comp1 (C.comp1 h g) f) = m1 at e1 e5 ⊢
    generalize F.map1 (C.comp1 h (C.comp1 g f)) = m2 at e3 e5 ⊢
    generalize F.map1 (C.comp1 h g) = mhg at e1 e2 ⊢
    generalize F.map1 (C.comp1 g f) = mgf at e3 e4 ⊢
    cases e5; cases e2; cases e4; cases e1
    simp only [castTwo, D.hcomp_id]
    generalize D.comp1 (D.comp1 (F.map1 h) (F.map1 g)) (F.map1 f) = d1 at e3 e6 ⊢
    cases e6
    simp only [D.vcomp_id_left]
  left_unit := fun {a b} f => by
    generalize congrArg F.map1 (C.comp1_id_left f) = e3
    generalize F.map1_comp (C.id1 b) f = e2
    generalize F.map1_id b = e1
    generalize D.comp1_id_left (F.map1 f) = e4
    generalize F.map1 (C.comp1 (C.id1 b) f) = m1 at e2 e3 ⊢
    generalize F.map1 (C.id1 b) = mid at e1 e2 ⊢
    cases e3; cases e1
    simp only [castTwo, D.hcomp_id]
    generalize D.comp1 (D.id1 (F.obj b)) (F.map1 f) = d1 at e2 e4 ⊢
    cases e4
    simp only [D.vcomp_id_left]
  right_unit := fun {a b} f => by
    generalize congrArg F.map1 (C.comp1_id_right f) = e3
    generalize F.map1_comp f (C.id1 a) = e2
    generalize F.map1_id a = e1
    generalize D.comp1_id_right (F.map1 f) = e4
    generalize F.map1 (C.comp1 f (C.id1 a)) = m1 at e2 e3 ⊢
    generalize F.map1 (C.id1 a) = mid at e1 e2 ⊢
    cases e3; cases e1
    simp only [castTwo, D.hcomp_id]
    generalize D.comp1 (F.map1 f) (D.id1 (F.obj a)) = d1 at e2 e4 ⊢
    cases e4
    simp only [D.vcomp_id_left]

/-- Specification of the strict 2-category of strict 2-functors and lax natural transformations. -/
structure FunLaxSpec (C D F : StrictTwoCat) where
  objEquiv : F.Obj ≃ StrictTwoFunctor C D
  homEquiv : (a b : F.Obj) →
    F.Hom a b ≃ LaxNatTrans (strictToPseudo (objEquiv a)) (strictToPseudo (objEquiv b))
  twoEquiv : {a b : F.Obj} → (η θ : F.Hom a b) →
    F.Two η θ ≃ Modification (homEquiv a b η) (homEquiv a b θ)
  twoEquiv_id : ∀ {a b : F.Obj} (η : F.Hom a b) (x : C.Obj),
    (twoEquiv η η (F.id2 η)).app x = D.id2 ((homEquiv a b η).app x)
  twoEquiv_vcomp : ∀ {a b : F.Obj} {η θ ζ : F.Hom a b} (n : F.Two θ ζ) (m : F.Two η θ) (x : C.Obj),
    (twoEquiv η ζ (F.vcomp n m)).app x =
      D.vcomp ((twoEquiv θ ζ n).app x) ((twoEquiv η θ m).app x)

/-- Specification of the strict 2-category of pseudofunctors and lax natural transformations. -/
structure PsFunLaxSpec (C D P : StrictTwoCat) where
  objEquiv : P.Obj ≃ Pseudofunctor C D
  homEquiv : (a b : P.Obj) → P.Hom a b ≃ LaxNatTrans (objEquiv a) (objEquiv b)
  twoEquiv : {a b : P.Obj} → (η θ : P.Hom a b) →
    P.Two η θ ≃ Modification (homEquiv a b η) (homEquiv a b θ)
  twoEquiv_id : ∀ {a b : P.Obj} (η : P.Hom a b) (x : C.Obj),
    (twoEquiv η η (P.id2 η)).app x = D.id2 ((homEquiv a b η).app x)
  twoEquiv_vcomp : ∀ {a b : P.Obj} {η θ ζ : P.Hom a b} (n : P.Two θ ζ) (m : P.Two η θ) (x : C.Obj),
    (twoEquiv η ζ (P.vcomp n m)).app x =
      D.vcomp ((twoEquiv θ ζ n).app x) ((twoEquiv η θ m).app x)

/-- Specification of the strict 2-category of pseudofunctors and pseudonatural transformations. -/
structure PsFunPseudoSpec (C D P : StrictTwoCat) where
  objEquiv : P.Obj ≃ Pseudofunctor C D
  homEquiv : (a b : P.Obj) → P.Hom a b ≃ PseudoNatTrans (objEquiv a) (objEquiv b)
  twoEquiv : {a b : P.Obj} → (η θ : P.Hom a b) →
    P.Two η θ ≃ Modification (homEquiv a b η).toLaxNatTrans (homEquiv a b θ).toLaxNatTrans
  twoEquiv_id : ∀ {a b : P.Obj} (η : P.Hom a b) (x : C.Obj),
    (twoEquiv η η (P.id2 η)).app x = D.id2 ((homEquiv a b η).app x)
  twoEquiv_vcomp : ∀ {a b : P.Obj} {η θ ζ : P.Hom a b} (n : P.Two θ ζ) (m : P.Two η θ) (x : C.Obj),
    (twoEquiv η ζ (P.vcomp n m)).app x =
      D.vcomp ((twoEquiv θ ζ n).app x) ((twoEquiv η θ m).app x)

/-- Composition of strict 2-functors. -/
def compStrictTwoFunctor {C D E : StrictTwoCat}
    (G : StrictTwoFunctor D E) (F : StrictTwoFunctor C D) : StrictTwoFunctor C E where
  obj := fun a => G.obj (F.obj a)
  map1 := fun f => G.map1 (F.map1 f)
  map2 := fun α => G.map2 (F.map2 α)
  map1_id := fun a => by rw [F.map1_id, G.map1_id]
  map1_comp := fun g f => by rw [F.map1_comp, G.map1_comp]
  map2_id := fun f => by rw [F.map2_id, G.map2_id]
  map2_vcomp := fun β α => by rw [F.map2_vcomp, G.map2_vcomp]
  map2_hcomp := fun {a b c g g' f f'} β α => by
    have hF := F.map2_hcomp β α
    have hG := G.map2_hcomp (F.map2 β) (F.map2 α)
    generalize F.map1_comp g f = h1 at hF ⊢
    generalize F.map1_comp g' f' = h2 at hF ⊢
    generalize F.map2 (C.hcomp β α) = m at hF ⊢
    generalize F.map1 (C.comp1 g f) = x1 at h1 m hF ⊢
    generalize F.map1 (C.comp1 g' f') = x2 at h2 m hF ⊢
    cases h1; cases h2
    simp only [castTwo] at hF ⊢
    rw [hF]
    exact hG

/-- Postcomposition strict 2-functor FunLax(D, E) → FunLax(D, E') induced by K : E → E'. -/
def IsPostcompFunLax {D E E' FDE FDE' : StrictTwoCat}
    (s : FunLaxSpec D E FDE) (s' : FunLaxSpec D E' FDE')
    (K : StrictTwoFunctor E E') (P : StrictTwoFunctor FDE FDE') : Prop :=
  ∀ a : FDE.Obj, s'.objEquiv (P.obj a) = compStrictTwoFunctor K (s.objEquiv a)

/-- Universal property of the lax Gray tensor product T ≅ C ⊗_lax D:
    StrictTwoFunctor(T, E) ≃ StrictTwoFunctor(C, FunLax(D, E)) naturally in E. -/
def IsLaxGrayTensor (C D T : StrictTwoCat) : Prop :=
  ∃ (φ : ∀ (E FDE : StrictTwoCat), FunLaxSpec D E FDE →
    (StrictTwoFunctor T E ≃ StrictTwoFunctor C FDE)),
    ∀ (E E' FDE FDE' : StrictTwoCat)
      (s : FunLaxSpec D E FDE) (s' : FunLaxSpec D E' FDE')
      (K : StrictTwoFunctor E E') (P : StrictTwoFunctor FDE FDE'),
      IsPostcompFunLax s s' K P →
      ∀ (H : StrictTwoFunctor T E),
        φ E' FDE' s' (compStrictTwoFunctor K H) =
          compStrictTwoFunctor P (φ E FDE s H)

/-- A biequivalence between strict 2-categories: a pseudofunctor that is
    essentially surjective on objects (up to internal equivalence) and
    locally an equivalence of hom-categories (essentially surjective on 1-cells
    up to 2-isomorphism and fully faithful on 2-cells). -/
structure Biequivalence (A B : StrictTwoCat) where
  functor : Pseudofunctor A B
  ess_surj_obj : ∀ b : B.Obj, ∃ a : A.Obj, Nonempty (InternalEquiv B (functor.obj a) b)
  ess_surj_hom : ∀ {a₁ a₂ : A.Obj} (g : B.Hom (functor.obj a₁) (functor.obj a₂)),
    ∃ f : A.Hom a₁ a₂, Nonempty (TwoIso B (functor.map1 f) g)
  full_faithful_two : ∀ {a₁ a₂ : A.Obj} (f₁ f₂ : A.Hom a₁ a₂),
    Function.Bijective (fun α : A.Two f₁ f₂ => functor.map2 α)

/-- Negative answer to MathOverflow 96611:
    There exist strict 2-categories C, D, E such that the lax Gray tensor product C ⊗_lax D
    exists, yet for EVERY strict 2-category T satisfying the lax Gray universal property
    and EVERY realization of PsFun_pseudo(T, E), PsFun_lax(D, E), and
    PsFun_pseudo(C, PsFun_lax(D, E)), there is NO biequivalence
      PsFun_pseudo(T, E) ≃ PsFun_pseudo(C, PsFun_lax(D, E)). -/
theorem main :
    ∃ (C D E : StrictTwoCat),
      (∃ T : StrictTwoCat, IsLaxGrayTensor C D T) ∧
      (∀ (T P₁ P₂ P₃ : StrictTwoCat),
        IsLaxGrayTensor C D T →
        PsFunPseudoSpec T E P₁ →
        PsFunLaxSpec D E P₂ →
        PsFunPseudoSpec C P₂ P₃ →
        IsEmpty (Biequivalence P₁ P₃)) := by
  sorry

end OMA.S_mo_96611
