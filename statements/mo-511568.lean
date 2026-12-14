import Mathlib.Logic.Function.Basic

namespace OMA.S_mo_511568

/-!
# Iterated Free Extensions of Categories by Adjunction Residues (MO-511568)

We formalize the presheaf left Kan extension adjunction `Lan_F ⊣ F*`, the residue carrier
`Carr(η_n)` (kernel pair `K_v` and epi-mono image `Q_v` of the unit component `η_{y(v)}`),
the free extension `C_{n+1} = C_n ⊔^{free} Carr(η_n)` with promotion functor `P_n` and
extended functor `F_{n+1} : C_{n+1} → Psh(D)`, and the resulting tower `C_0 → C_1 → C_2 → ⋯`.

The main theorem establishes:
1. The presheaf adjunction `Lan_F ⊣ F*` and the exact characterization of `η_{y(v)}` being
   monic or an isomorphism via `F` on hom-sets.
2. The structural properties of the free extension step: `P_n` is faithful, reflects
   isomorphisms, satisfies the edge-locality invariant (no new morphism between `C_n`-objects
   that previously had none), and commutes with `F_{n+1}`.
3. Complete answer to Q2 (Stabilization): the tower stabilizes at some finite stage `n` if
   and only if it stabilizes at stage `0`, if and only if `F_0` is fully faithful.
4. Complete answer to Q3 (Lan-faithfulness frontier): `F` fully faithful implies `η_X` is an
   isomorphism for all `X`; `η_X` monic for all `X` implies `F` is faithful; the bicyclic
   monoid (via `End(Nat)`) gives a faithful functor whose unit collapses a torsion presheaf;
   and the 4-object crown poset with its locally-constant Möbius `Bool`-presheaf refutes
   the conjecture that faithful + torsion-free implies `η_X` monic.
-/

/-! ### Small Categories, Functors, Presheaves, and Natural Transformations -/

structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

structure CatFunctor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)

def CatFunctor.Faithful {C D : SmallCat} (F : CatFunctor C D) : Prop :=
  ∀ {X Y : C.Obj}, Function.Injective (F.map (X := X) (Y := Y))

def CatFunctor.FullyFaithful {C D : SmallCat} (F : CatFunctor C D) : Prop :=
  ∀ {X Y : C.Obj}, Function.Bijective (F.map (X := X) (Y := Y))

structure Presheaf (C : SmallCat) where
  obj : C.Obj → Type
  map : ∀ {X Y : C.Obj}, C.Hom X Y → obj Y → obj X
  map_id : ∀ (X : C.Obj) (x : obj X), map (C.id X) x = x
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) (z : obj Z),
    map (C.comp f g) z = map f (map g z)

def Presheaf.IsTorsionFree {C : SmallCat} (P : Presheaf C) : Prop :=
  ∀ {X Y : C.Obj} (f : C.Hom X Y), Function.Injective (P.map f)

structure NatTrans {C : SmallCat} (P Q : Presheaf C) where
  app : ∀ X : C.Obj, P.obj X → Q.obj X
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y) (y : P.obj Y),
    Q.map f (app Y y) = app X (P.map f y)

def NatTrans.id {C : SmallCat} (P : Presheaf C) : NatTrans P P where
  app := fun _ x => x
  naturality := fun _ _ => rfl

def NatTrans.comp {C : SmallCat} {P Q R : Presheaf C}
    (α : NatTrans P Q) (β : NatTrans Q R) : NatTrans P R where
  app := fun X x => β.app X (α.app X x)
  naturality := fun f y => Eq.trans (β.naturality f (α.app _ y)) (congrArg (β.app _) (α.naturality f y))

def NatTrans.IsMonic {C : SmallCat} {P Q : Presheaf C} (α : NatTrans P Q) : Prop :=
  ∀ X : C.Obj, Function.Injective (α.app X)

def NatTrans.IsIso {C : SmallCat} {P Q : Presheaf C} (α : NatTrans P Q) : Prop :=
  ∀ X : C.Obj, Function.Bijective (α.app X)

def yoneda (C : SmallCat) (v : C.Obj) : Presheaf C where
  obj := fun u => C.Hom u v
  map := fun f g => C.comp f g
  map_id := fun _ g => C.id_comp g
  map_comp := fun f g h => C.assoc f g h

def yonedaMap (C : SmallCat) {u v : C.Obj} (h : C.Hom u v) : NatTrans (yoneda C u) (yoneda C v) where
  app := fun _ f => C.comp f h
  naturality := fun f g => (C.assoc f g h).symm

/-! ### Precomposition `F*` and Left Kan Extension `Lan_F` -/

def precomp {C D : SmallCat} (F : CatFunctor C D) (Y : Presheaf D) : Presheaf C where
  obj := fun c => Y.obj (F.obj c)
  map := fun f y => Y.map (F.map f) y
  map_id := fun c y => Eq.trans (congrArg (fun h => Y.map h y) (F.map_id c)) (Y.map_id (F.obj c) y)
  map_comp := fun f g z =>
    Eq.trans (congrArg (fun h => Y.map h z) (F.map_comp f g)) (Y.map_comp (F.map f) (F.map g) z)

inductive LanRel {C D : SmallCat} (F : CatFunctor C D) (X : Presheaf C) (d : D.Obj) :
    (Σ c : C.Obj, D.Hom d (F.obj c) × X.obj c) →
    (Σ c : C.Obj, D.Hom d (F.obj c) × X.obj c) → Prop where
  | step {c' c : C.Obj} (f : C.Hom c' c) (g : D.Hom d (F.obj c')) (x : X.obj c) :
      LanRel F X d ⟨c, D.comp g (F.map f), x⟩ ⟨c', g, X.map f x⟩

def lan {C D : SmallCat} (F : CatFunctor C D) (X : Presheaf C) : Presheaf D where
  obj := fun d => Quot (LanRel F X d)
  map := fun {d' _} h =>
    Quot.lift
      (fun p => Quot.mk (LanRel F X d') ⟨p.1, D.comp h p.2.1, p.2.2⟩)
      (fun _ _ r =>
        match r with
        | .step f g x =>
            Eq.trans
              (congrArg (fun k => Quot.mk (LanRel F X d') ⟨_, k, x⟩) (D.assoc h g (F.map f)).symm)
              (Quot.sound (.step f (D.comp h g) x)))
  map_id := fun d =>
    Quot.ind
      (fun p => congrArg (fun k => Quot.mk (LanRel F X d) ⟨p.1, k, p.2.2⟩) (D.id_comp p.2.1))
  map_comp := fun h1 h2 =>
    Quot.ind
      (fun p => congrArg (fun k => Quot.mk (LanRel F X _) ⟨p.1, k, p.2.2⟩) (D.assoc h1 h2 p.2.1))

def lanUnit {C D : SmallCat} (F : CatFunctor C D) (X : Presheaf C) :
    NatTrans X (precomp F (lan F X)) where
  app := fun c x => Quot.mk (LanRel F X (F.obj c)) ⟨c, D.id (F.obj c), x⟩
  naturality := fun f y =>
    Eq.trans
      (congrArg (fun k => Quot.mk (LanRel F X _) ⟨_, k, y⟩)
        (Eq.trans (D.comp_id (F.map f)) (D.id_comp (F.map f)).symm))
      (Quot.sound (.step f (D.id _) y))

def lanAdjForward {C D : SmallCat} (F : CatFunctor C D) (X : Presheaf C) (Y : Presheaf D)
    (α : NatTrans (lan F X) Y) : NatTrans X (precomp F Y) where
  app := fun c x => α.app (F.obj c) ((lanUnit F X).app c x)
  naturality := fun f y =>
    Eq.trans
      (α.naturality (F.map f) ((lanUnit F X).app _ y))
      (congrArg (α.app _) ((lanUnit F X).naturality f y))

def lanAdjBackward {C D : SmallCat} (F : CatFunctor C D) (X : Presheaf C) (Y : Presheaf D)
    (β : NatTrans X (precomp F Y)) : NatTrans (lan F X) Y where
  app := fun _ =>
    Quot.lift
      (fun p => Y.map p.2.1 (β.app p.1 p.2.2))
      (fun _ _ r =>
        match r with
        | .step f g x =>
            Eq.trans
              (Y.map_comp g (F.map f) (β.app _ x))
              (congrArg (Y.map g) (β.naturality f x)))
  naturality := fun h =>
    Quot.ind
      (fun p => (Y.map_comp h p.2.1 (β.app p.1 p.2.2)).symm)

/-! ### Presheaf-Valued Functors `F_n : C_n → Psh(D)` and Realization–Nerve Adjunction -/

structure PshFunctor (C D : SmallCat) where
  obj : C.Obj → Presheaf D
  map : ∀ {X Y : C.Obj}, C.Hom X Y → NatTrans (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = NatTrans.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = NatTrans.comp (map f) (map g)

def PshFunctor.Faithful {C D : SmallCat} (F : PshFunctor C D) : Prop :=
  ∀ {X Y : C.Obj}, Function.Injective (F.map (X := X) (Y := Y))

def PshFunctor.ofFunctor {C D : SmallCat} (F : CatFunctor C D) : PshFunctor C D where
  obj := fun c => yoneda D (F.obj c)
  map := fun f => yonedaMap D (F.map f)
  map_id := fun c =>
    let ntEq : ∀ {P Q : Presheaf D} {α β : NatTrans P Q}, α.app = β.app → α = β :=
      fun {_ _ α β} h => match α, β, h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
    ntEq (funext fun _ => funext fun g =>
      Eq.trans (congrArg (D.comp g) (F.map_id c)) (D.comp_id g))
  map_comp := fun f g =>
    let ntEq : ∀ {P Q : Presheaf D} {α β : NatTrans P Q}, α.app = β.app → α = β :=
      fun {_ _ α β} h => match α, β, h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
    ntEq (funext fun _ => funext fun k =>
      Eq.trans (congrArg (D.comp k) (F.map_comp f g)) (D.assoc k (F.map f) (F.map g)).symm)

inductive RealRel {C D : SmallCat} (F : PshFunctor C D) (P : Presheaf C) (d : D.Obj) :
    (Σ c : C.Obj, (F.obj c).obj d × P.obj c) →
    (Σ c : C.Obj, (F.obj c).obj d × P.obj c) → Prop where
  | step {c' c : C.Obj} (f : C.Hom c' c) (s : (F.obj c').obj d) (x : P.obj c) :
      RealRel F P d ⟨c, (F.map f).app d s, x⟩ ⟨c', s, P.map f x⟩

def real {C D : SmallCat} (F : PshFunctor C D) (P : Presheaf C) : Presheaf D where
  obj := fun d => Quot (RealRel F P d)
  map := fun {d' _} h =>
    Quot.lift
      (fun p => Quot.mk (RealRel F P d') ⟨p.1, (F.obj p.1).map h p.2.1, p.2.2⟩)
      (fun _ _ r =>
        match r with
        | .step f s x =>
            Eq.trans
              (congrArg (fun t => Quot.mk (RealRel F P d') ⟨_, t, x⟩) ((F.map f).naturality h s))
              (Quot.sound (.step f ((F.obj _).map h s) x)))
  map_id := fun d =>
    Quot.ind
      (fun p => congrArg (fun t => Quot.mk (RealRel F P d) ⟨p.1, t, p.2.2⟩) ((F.obj p.1).map_id d p.2.1))
  map_comp := fun h1 h2 =>
    Quot.ind
      (fun p => congrArg (fun t => Quot.mk (RealRel F P _) ⟨p.1, t, p.2.2⟩) ((F.obj p.1).map_comp h1 h2 p.2.1))

def realMap {C D : SmallCat} (F : PshFunctor C D) {P Q : Presheaf C} (α : NatTrans P Q) :
    NatTrans (real F P) (real F Q) where
  app := fun d =>
    Quot.lift
      (fun p => Quot.mk (RealRel F Q d) ⟨p.1, p.2.1, α.app p.1 p.2.2⟩)
      (fun _ _ r =>
        match r with
        | .step f s x =>
            Eq.trans
              (Quot.sound (.step f s (α.app _ x)))
              (congrArg (fun y => Quot.mk (RealRel F Q d) ⟨_, s, y⟩) (α.naturality f x)))
  naturality := fun _ => Quot.ind (fun _ => rfl)

def nerve {C D : SmallCat} (F : PshFunctor C D) (Y : Presheaf D) : Presheaf C where
  obj := fun c => NatTrans (F.obj c) Y
  map := fun f α => NatTrans.comp (F.map f) α
  map_id := fun c α => congrArg (fun β => NatTrans.comp β α) (F.map_id c)
  map_comp := fun f g α => congrArg (fun β => NatTrans.comp β α) (F.map_comp f g)

def realUnit {C D : SmallCat} (F : PshFunctor C D) (P : Presheaf C) :
    NatTrans P (nerve F (real F P)) where
  app := fun c x =>
    { app := fun d s => Quot.mk (RealRel F P d) ⟨c, s, x⟩
      naturality := fun _ _ => rfl }
  naturality := fun f y =>
    let ntEq : ∀ {A B : Presheaf D} {α β : NatTrans A B}, α.app = β.app → α = β :=
      fun {_ _ α β} h => match α, β, h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
    ntEq (funext fun _ => funext fun s => Quot.sound (.step f s y))

def realYonedaFwd {C D : SmallCat} (F : PshFunctor C D) (v : C.Obj) :
    NatTrans (real F (yoneda C v)) (F.obj v) where
  app := fun d =>
    Quot.lift
      (fun p => (F.map p.2.2).app d p.2.1)
      (fun _ _ r =>
        match r with
        | .step f s g =>
            congrArg (fun α => α.app d s) (F.map_comp f g).symm)
  naturality := fun h =>
    Quot.ind
      (fun p => (F.map p.2.2).naturality h p.2.1)

def realYonedaBwd {C D : SmallCat} (F : PshFunctor C D) (v : C.Obj) :
    NatTrans (F.obj v) (real F (yoneda C v)) where
  app := fun d s => Quot.mk (RealRel F (yoneda C v) d) ⟨v, s, C.id v⟩
  naturality := fun _ _ => rfl

/-! ### Step 1: Residue Carrier `Carr(η_n)` -/

def IsFailureLocus {C D : SmallCat} (F : PshFunctor C D) (v : C.Obj) : Prop :=
  ¬ (realUnit F (yoneda C v)).IsIso

def KernelPair {C D : SmallCat} (F : PshFunctor C D) (v : C.Obj) : Presheaf C where
  obj := fun u =>
    { p : C.Hom u v × C.Hom u v //
      (realUnit F (yoneda C v)).app u p.1 = (realUnit F (yoneda C v)).app u p.2 }
  map := fun f p =>
    ⟨(C.comp f p.1.1, C.comp f p.1.2),
      Eq.trans
        ((realUnit F (yoneda C v)).naturality f p.1.1).symm
        (Eq.trans
          (congrArg ((nerve F (real F (yoneda C v))).map f) p.2)
          ((realUnit F (yoneda C v)).naturality f p.1.2))⟩
  map_id := fun _ p => Subtype.ext (Prod.ext (C.id_comp p.1.1) (C.id_comp p.1.2))
  map_comp := fun f g p => Subtype.ext (Prod.ext (C.assoc f g p.1.1) (C.assoc f g p.1.2))

def kernelProj1 {C D : SmallCat} (F : PshFunctor C D) (v : C.Obj) :
    NatTrans (KernelPair F v) (yoneda C v) where
  app := fun _ p => p.1.1
  naturality := fun _ _ => rfl

def ImageRel {C D : SmallCat} (F : PshFunctor C D) (v u : C.Obj) (f g : C.Hom u v) : Prop :=
  (realUnit F (yoneda C v)).app u f = (realUnit F (yoneda C v)).app u g

def ImagePsh {C D : SmallCat} (F : PshFunctor C D) (v : C.Obj) : Presheaf C where
  obj := fun u => Quot (ImageRel F v u)
  map := fun {u' _} f =>
    Quot.lift
      (fun g => Quot.mk (ImageRel F v u') (C.comp f g))
      (fun g1 g2 h =>
        Quot.sound
          (Eq.trans
            ((realUnit F (yoneda C v)).naturality f g1).symm
            (Eq.trans
              (congrArg ((nerve F (real F (yoneda C v))).map f) h)
              ((realUnit F (yoneda C v)).naturality f g2))))
  map_id := fun _ => Quot.ind (fun g => congrArg (Quot.mk _) (C.id_comp g))
  map_comp := fun f g => Quot.ind (fun h => congrArg (Quot.mk _) (C.assoc f g h))

def imageQuot {C D : SmallCat} (F : PshFunctor C D) (v : C.Obj) :
    NatTrans (yoneda C v) (ImagePsh F v) where
  app := fun u f => Quot.mk (ImageRel F v u) f
  naturality := fun _ _ => rfl

def CarrOb {C D : SmallCat} (F : PshFunctor C D) : Type :=
  { p : C.Obj × Bool // IsFailureLocus F p.1 }

def carrPsh {C D : SmallCat} (F : PshFunctor C D) (A : CarrOb F) : Presheaf C :=
  if A.1.2 then ImagePsh F A.1.1 else KernelPair F A.1.1

def CarrCat {C D : SmallCat} (F : PshFunctor C D) : SmallCat where
  Obj := CarrOb F
  Hom := fun A B => NatTrans (carrPsh F A) (carrPsh F B)
  id := fun A => NatTrans.id (carrPsh F A)
  comp := fun α β => NatTrans.comp α β
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-! ### Step 2: Free Extension `C_{n+1} = C_n ⊔^{free} Carr(η_n)` -/

abbrev FreeExtOb {C D : SmallCat} (F : PshFunctor C D) : Type :=
  Sum C.Obj (CarrOb F)

inductive FreeExtGen {C D : SmallCat} (F : PshFunctor C D) :
    FreeExtOb F → FreeExtOb F → Type where
  | ofBase {X Y : C.Obj} (f : C.Hom X Y) : FreeExtGen F (Sum.inl X) (Sum.inl Y)
  | ofCarr {A B : CarrOb F} (α : (CarrCat F).Hom A B) : FreeExtGen F (.inr A) (.inr B)
  | anchorK (v : C.Obj) (hv : IsFailureLocus F v) :
      FreeExtGen F (.inr ⟨(v, false), hv⟩) (.inl v)
  | anchorQ (v : C.Obj) (hv : IsFailureLocus F v) :
      FreeExtGen F (.inl v) (.inr ⟨(v, true), hv⟩)

inductive FreeExtPath {C D : SmallCat} (F : PshFunctor C D) :
    FreeExtOb F → FreeExtOb F → Type where
  | nil (X : FreeExtOb F) : FreeExtPath F X X
  | cons {X Y Z : FreeExtOb F} (e : FreeExtGen F X Y) (p : FreeExtPath F Y Z) : FreeExtPath F X Z

noncomputable def FreeExtPath.append {C D : SmallCat} {F : PshFunctor C D} {X Y Z : FreeExtOb F}
    (p : FreeExtPath F X Y) (q : FreeExtPath F Y Z) : FreeExtPath F X Z :=
  FreeExtPath.rec
    (motive := fun X Y _ => FreeExtPath F Y Z → FreeExtPath F X Z)
    (fun _ q => q)
    (fun e _ ih q => FreeExtPath.cons e (ih q))
    p q

inductive FreeExtRel {C D : SmallCat} (F : PshFunctor C D) :
    ∀ {X Y : FreeExtOb F}, FreeExtPath F X Y → FreeExtPath F X Y → Prop where
  | base_id (X : C.Obj) :
      FreeExtRel F (.cons (.ofBase (C.id X)) (.nil (.inl X))) (.nil (.inl X))
  | base_comp {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) :
      FreeExtRel F (.cons (.ofBase (C.comp f g)) (.nil (.inl Z)))
        (.cons (.ofBase f) (.cons (.ofBase g) (.nil (.inl Z))))
  | carr_id (A : CarrOb F) :
      FreeExtRel F (.cons (.ofCarr ((CarrCat F).id A)) (.nil (.inr A))) (.nil (.inr A))
  | carr_comp {A B E : CarrOb F} (α : (CarrCat F).Hom A B) (β : (CarrCat F).Hom B E) :
      FreeExtRel F (.cons (.ofCarr ((CarrCat F).comp α β)) (.nil (.inr E)))
        (.cons (.ofCarr α) (.cons (.ofCarr β) (.nil (.inr E))))
  | congr_left {X Y Z : FreeExtOb F} (p : FreeExtPath F X Y) {q1 q2 : FreeExtPath F Y Z} :
      FreeExtRel F q1 q2 → FreeExtRel F (p.append q1) (p.append q2)
  | congr_right {X Y Z : FreeExtOb F} {p1 p2 : FreeExtPath F X Y} (q : FreeExtPath F Y Z) :
      FreeExtRel F p1 p2 → FreeExtRel F (p1.append q) (p2.append q)

noncomputable def FreeExtCat {C D : SmallCat} (F : PshFunctor C D) : SmallCat where
  Obj := FreeExtOb F
  Hom := fun X Y => Quot (FreeExtRel F (X := X) (Y := Y))
  id := fun X => Quot.mk _ (.nil X)
  comp := fun {_ _ _} =>
    Quot.lift
      (fun p =>
        Quot.lift
          (fun q => Quot.mk (FreeExtRel F) (p.append q))
          (fun _ _ hq => Quot.sound (.congr_left p hq)))
      (fun _ _ hp =>
        funext (Quot.ind (fun r => Quot.sound (.congr_right r hp))))
  id_comp := Quot.ind (fun _ => rfl)
  comp_id :=
    Quot.ind fun p =>
      congrArg (Quot.mk _)
        (FreeExtPath.rec (motive := fun _ Y p => p.append (.nil Y) = p)
          (fun _ => rfl) (fun e _ ih => congrArg (FreeExtPath.cons e) ih) p)
  assoc :=
    Quot.ind fun p' => Quot.ind fun q' => Quot.ind fun r' =>
      congrArg (Quot.mk _)
        (FreeExtPath.rec
          (motive := fun _ X p => ∀ (Y Z : FreeExtOb F) (q : FreeExtPath F X Y) (r : FreeExtPath F Y Z),
            (p.append q).append r = p.append (q.append r))
          (fun _ _ _ _ _ => rfl)
          (fun e _ ih Y Z q r => congrArg (FreeExtPath.cons e) (ih Y Z q r))
          p' _ _ q' r')

def promote {C D : SmallCat} (F : PshFunctor C D) : CatFunctor C (FreeExtCat F) where
  obj := Sum.inl
  map := fun f => Quot.mk _ (.cons (.ofBase f) (.nil _))
  map_id := fun X => Quot.sound (.base_id X)
  map_comp := fun f g => Quot.sound (.base_comp f g)

abbrev extendObj {C D : SmallCat} (F : PshFunctor C D) : FreeExtOb F → Presheaf D
  | .inl X => F.obj X
  | .inr A => real F (carrPsh F A)

def extendGen {C D : SmallCat} (F : PshFunctor C D) :
    ∀ {X Y : FreeExtOb F}, FreeExtGen F X Y → NatTrans (extendObj F X) (extendObj F Y)
  | _, _, .ofBase f => F.map f
  | _, _, .ofCarr α => realMap F α
  | _, _, .anchorK v _ => NatTrans.comp (realMap F (kernelProj1 F v)) (realYonedaFwd F v)
  | _, _, .anchorQ v _ => NatTrans.comp (realYonedaBwd F v) (realMap F (imageQuot F v))

def extendPath {C D : SmallCat} (F : PshFunctor C D) :
    ∀ {X Y : FreeExtOb F}, FreeExtPath F X Y → NatTrans (extendObj F X) (extendObj F Y)
  | _, _, .nil X => NatTrans.id (extendObj F X)
  | _, _, .cons e p => NatTrans.comp (extendGen F e) (extendPath F p)

def extendFunctor {C D : SmallCat} (F : PshFunctor C D) : PshFunctor (FreeExtCat F) D :=
  let ntExt : ∀ {P Q : Presheaf D} {α β : NatTrans P Q}, α.app = β.app → α = β :=
    fun {_ _ α β} h =>
      match α, β, h with
      | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
  let extAppend :
      ∀ {X Y Z : FreeExtOb F} (p : FreeExtPath F X Y) (q : FreeExtPath F Y Z),
        extendPath F (p.append q) = NatTrans.comp (extendPath F p) (extendPath F q) :=
    fun p q =>
      FreeExtPath.rec
        (motive := fun _ Y p => ∀ (Z : FreeExtOb F) (q : FreeExtPath F Y Z),
          extendPath F (p.append q) = NatTrans.comp (extendPath F p) (extendPath F q))
        (fun _ _ _ => rfl)
        (fun e _ ih Z q => congrArg (NatTrans.comp (extendGen F e)) (ih Z q))
        p _ q
  let extRel :
      ∀ {X Y : FreeExtOb F} {p1 p2 : FreeExtPath F X Y},
        FreeExtRel F p1 p2 → extendPath F p1 = extendPath F p2 :=
    fun h =>
      FreeExtRel.rec
        (motive := fun {_ _} p1 p2 _ => extendPath F p1 = extendPath F p2)
        (fun X => F.map_id X)
        (fun f g => F.map_comp f g)
        (fun _ => ntExt (funext fun _ => funext (Quot.ind (fun _ => rfl))))
        (fun _ _ => ntExt (funext fun _ => funext (Quot.ind (fun _ => rfl))))
        (fun p _ _ _ ih =>
          Eq.trans (extAppend p _)
            (Eq.trans (congrArg (NatTrans.comp (extendPath F p)) ih)
              (extAppend p _).symm))
        (fun q _ ih =>
          Eq.trans (extAppend _ q)
            (Eq.trans (congrArg (fun α => NatTrans.comp α (extendPath F q)) ih)
              (extAppend _ q).symm))
        h
  { obj := extendObj F
    map := Quot.lift (extendPath F) (fun _ _ h => extRel h)
    map_id := fun _ => rfl
    map_comp := Quot.ind fun p' => Quot.ind fun q' => extAppend p' q' }

/-! ### Step 3: The Iterated Tower `C_0 → C_1 → C_2 → ⋯` -/

noncomputable def tower {C0 D : SmallCat} (F0 : CatFunctor C0 D) :
    Nat → Σ C : SmallCat, PshFunctor C D
  | 0 => ⟨C0, PshFunctor.ofFunctor F0⟩
  | n + 1 =>
      let prev := tower F0 n
      ⟨FreeExtCat prev.2, extendFunctor prev.2⟩

noncomputable def towerFunc {C0 D : SmallCat} (F0 : CatFunctor C0 D) (n : Nat) :
    PshFunctor (tower F0 n).1 D :=
  (tower F0 n).2

/-! ### Q3 Counterexamples: Bicyclic Action via `End(Nat)` and 4-Crown Möbius Presheaf -/

def NatCat : SmallCat where
  Obj := Unit
  Hom := fun _ _ => Nat
  id := fun _ => 0
  comp := fun m n => m + n
  id_comp := Nat.zero_add
  comp_id := Nat.add_zero
  assoc := Nat.add_assoc

def EndNatCat : SmallCat where
  Obj := Unit
  Hom := fun _ _ => Nat → Nat
  id := fun _ => fun n => n
  comp := fun f g => fun n => f (g n)
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

def bicyclicIncl : CatFunctor NatCat EndNatCat where
  obj := fun _ => ()
  map := fun (k : Nat) (n : Nat) => n + k
  map_id := fun _ => funext Nat.add_zero
  map_comp := fun (m k : Nat) => funext fun n =>
    Eq.trans (congrArg (Nat.add n) (Nat.add_comm m k)) (Nat.add_assoc n k m).symm

def bicyclicTorsionPsh : Presheaf NatCat where
  obj := fun _ => Fin 3
  map := fun (k : Nat) x => if k = 0 then x else ⟨2, Nat.lt_succ_self 2⟩
  map_id := fun _ _ => rfl
  map_comp := fun (m k : Nat) _ =>
    match m, k with
    | 0, 0 => rfl
    | 0, _ + 1 => rfl
    | _ + 1, 0 => rfl
    | _ + 1, _ + 1 => rfl

inductive CrownObj : Type where
  | a0 | a1 | b0 | b1

inductive CrownHom : CrownObj → CrownObj → Type where
  | id (x : CrownObj) : CrownHom x x
  | f0 : CrownHom .b0 .a0
  | g0 : CrownHom .b0 .a1
  | f1 : CrownHom .b1 .a0
  | g1 : CrownHom .b1 .a1

def crownComp : ∀ {X Y Z : CrownObj}, CrownHom X Y → CrownHom Y Z → CrownHom X Z
  | _, _, _, .id _, h => h
  | _, _, _, h, .id _ => h

def CrownCat : SmallCat where
  Obj := CrownObj
  Hom := CrownHom
  id := CrownHom.id
  comp := crownComp
  id_comp := fun _ => rfl
  comp_id := fun h =>
    match h with
    | .id _ => rfl
    | .f0 => rfl
    | .g0 => rfl
    | .f1 => rfl
    | .g1 => rfl
  assoc := fun f g h =>
    match f, g, h with
    | .id _, _, _ => rfl
    | .f0, .id _, _ => rfl
    | .g0, .id _, _ => rfl
    | .f1, .id _, _ => rfl
    | .g1, .id _, _ => rfl

def TermCat : SmallCat where
  Obj := Unit
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

def crownToTerm : CatFunctor CrownCat TermCat where
  obj := fun _ => ()
  map := fun _ => ()
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def crownMobiusPsh : Presheaf CrownCat where
  obj := fun _ => Bool
  map := fun {X Y} (h : CrownHom X Y) b =>
    match h with
    | .g1 => !b
    | _ => b
  map_id := fun _ _ => rfl
  map_comp := fun {X Y Z} (f : CrownHom X Y) (g : CrownHom Y Z) _ =>
    match X, Y, Z, f, g with
    | _, _, _, .id _, .id _ => rfl
    | _, _, _, .id _, .f0 => rfl
    | _, _, _, .id _, .g0 => rfl
    | _, _, _, .id _, .f1 => rfl
    | _, _, _, .id _, .g1 => rfl
    | _, _, _, .f0, .id _ => rfl
    | _, _, _, .g0, .id _ => rfl
    | _, _, _, .f1, .id _ => rfl
    | _, _, _, .g1, .id _ => rfl

/-! ### Main Theorem -/

theorem main :
    -- Part 1: Presheaf adjunction Lan_F ⊣ F* and representable unit characterization
    (∀ (C D : SmallCat) (F : CatFunctor C D),
      (∀ (X : Presheaf C) (Y : Presheaf D),
        (∀ α : NatTrans (lan F X) Y, lanAdjBackward F X Y (lanAdjForward F X Y α) = α) ∧
        (∀ β : NatTrans X (precomp F Y), lanAdjForward F X Y (lanAdjBackward F X Y β) = β)) ∧
      (∀ v : C.Obj,
        ((lanUnit F (yoneda C v)).IsMonic ↔
          ∀ u : C.Obj, Function.Injective (F.map (X := u) (Y := v))) ∧
        ((lanUnit F (yoneda C v)).IsIso ↔
          ∀ u : C.Obj, Function.Bijective (F.map (X := u) (Y := v))))) ∧
    -- Part 2: Free extension step (promotion faithfulness, iso-reflection, edge-locality, compatibility)
    (∀ (C D : SmallCat) (F : PshFunctor C D),
      (promote F).Faithful ∧
      (∀ (X Y : C.Obj) (f : C.Hom X Y),
        (∃ g : (FreeExtCat F).Hom (Sum.inl Y) (Sum.inl X),
          (FreeExtCat F).comp ((promote F).map f) g = (FreeExtCat F).id (Sum.inl X) ∧
          (FreeExtCat F).comp g ((promote F).map f) = (FreeExtCat F).id (Sum.inl Y)) →
        ∃ g : C.Hom Y X, C.comp f g = C.id X ∧ C.comp g f = C.id Y) ∧
      (∀ X Y : C.Obj,
        Nonempty ((FreeExtCat F).Hom (Sum.inl X) (Sum.inl Y)) ↔ Nonempty (C.Hom X Y)) ∧
      (∀ X : C.Obj, (extendFunctor F).obj (Sum.inl X) = F.obj X) ∧
      (∀ {X Y : C.Obj} (f : C.Hom X Y),
        ((extendFunctor F).map ((promote F).map f)).app = (F.map f).app)) ∧
    -- Part 3 (Q2): Complete stabilization classification for the iterated tower
    (∀ (C0 D : SmallCat) (F0 : CatFunctor C0 D),
      (¬ Nonempty (CarrOb (towerFunc F0 0)) ↔ F0.FullyFaithful) ∧
      (¬ F0.FullyFaithful →
        ¬ (towerFunc F0 1).Faithful ∧ ∀ n : Nat, Nonempty (CarrOb (towerFunc F0 n))) ∧
      ((∃ n : Nat, ¬ Nonempty (CarrOb (towerFunc F0 n))) ↔ F0.FullyFaithful)) ∧
    -- Part 4 (Q3): Complete Lan-faithfulness frontier & torsion-free counterexample
    ((∀ (C D : SmallCat) (F : CatFunctor C D),
        (F.FullyFaithful → ∀ X : Presheaf C, (lanUnit F X).IsIso) ∧
        ((∀ X : Presheaf C, (lanUnit F X).IsMonic) → F.Faithful)) ∧
      (bicyclicIncl.Faithful ∧ ¬ (lanUnit bicyclicIncl bicyclicTorsionPsh).IsMonic) ∧
      (crownToTerm.Faithful ∧ crownMobiusPsh.IsTorsionFree ∧
        (∀ {X Y : CrownCat.Obj} (f : CrownCat.Hom X Y),
          Function.Bijective (crownMobiusPsh.map f)) ∧
        ¬ (lanUnit crownToTerm crownMobiusPsh).IsMonic)) := by
  sorry

end OMA.S_mo_511568
