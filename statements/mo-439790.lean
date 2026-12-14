import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_439790

/-!
# Push-Forward of a Locally Constant Sheaf Along Homotopic Submersions (MO-439790)

Let `f, g : X → Y` be homotopic proper smooth submersions (locally trivial fiber bundles
with compact fibers) between compact smooth manifolds, and let `E` be a locally constant
sheaf on `X`. The answer to MO-439790 is **YES**: `Rf_*(E) ≅ Rg_*(E)` in `D^b(Y)`.

The conceptual proof combines three ingredients:
1. By Ehresmann's theorem and proper base change, `Rf_*(E)` and `Rg_*(E)` both lie in the
   full subcategory `D_lc(Y) ⊆ D(Y)` of complexes with locally constant cohomology sheaves.
2. Since `f ≃ g`, homotopy invariance of locally constant sheaves gives a natural
   isomorphism `η : f^*|_{D_lc(Y)} ≅ g^*|_{D_lc(Y)}`.
3. By the `(f^*, Rf_*)` and `(g^*, Rg_*)` adjunctions, for every `F ∈ D_lc(Y)` there is a
   natural bijection `Hom(F, Rf_*(E)) ≃ Hom(f^* F, E) ≃ Hom(g^* F, E) ≃ Hom(F, Rg_*(E))`.
   By the Yoneda lemma on `D_lc(Y)`, this yields a canonical isomorphism
   `Rf_*(E) ≅ Rg_*(E)` natural in `E`.

We formalize:
1. General categorical Yoneda-adjunction pushforward theorem: given adjunctions
   `(f^* ⊣ Rf_*)` and `(g^* ⊣ Rg_*)`, a full subcategory `LC` of `D_Y`, and a natural
   isomorphism `η : f^*|_{LC} ≅ g^*|_{LC}`, any object `E` with `LC (Rf_* E)` and
   `LC (Rg_* E)` satisfies `Rf_* E ≅ Rg_* E`, canonically and naturally in `E`.
2. Geometric homotopy invariance on local systems: for spaces equipped with path-groupoid
   structure, any homotopy `H : f ≃ g` induces a natural isomorphism `f^* ≅ g^*` of
   pullback functors on local systems via parallel transport along `H`.
3. Sharpness witnesses:
   - (3A) Concrete positive witness where `f ≃ g` and `LC (Rf_* E)`, `LC (Rg_* E)` hold,
     yielding an explicit isomorphism `Rf_* E ≅ Rg_* E`.
   - (3B) Concrete skyscraper-sheaf counterexample over the connected 2-point space `Bool`
     with homotopic non-submersions `f, g : PUnit → Bool` (`false` vs `true`): `(f^* ⊣ f_*)`
     and `(g^* ⊣ g_*)` are genuine adjunctions with `f^*|_{LC} ≅ g^*|_{LC}` and
     `Hom(F, f_* Z) ≃ Hom(F, g_* Z)` for all `F ∈ LC`, yet `f_* Z ≇ g_* Z` because
     skyscraper sheaves fail local constancy (`f_* Z ∉ LC`, `g_* Z ∉ LC`).
-/

/-! ## Categories, Functors, Natural Isomorphisms, and Adjunctions -/

structure Cat.{u} where
  Obj : Type u
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

structure CatIso (C : Cat) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp hom inv = C.id Y
  inv_hom : C.comp inv hom = C.id X

structure CatFunctor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

structure Adjunction {C D : Cat} (L : CatFunctor C D) (R : CatFunctor D C) where
  homEquiv : ∀ (X : C.Obj) (Y : D.Obj), D.Hom (L.obj X) Y ≃ C.Hom X (R.obj Y)
  nat_left : ∀ {X1 X2 : C.Obj} {Y : D.Obj} (u : C.Hom X1 X2) (h : D.Hom (L.obj X2) Y),
    (homEquiv X1 Y) (D.comp h (L.map u)) = C.comp ((homEquiv X2 Y) h) u
  nat_right : ∀ {X : C.Obj} {Y1 Y2 : D.Obj} (v : D.Hom Y1 Y2) (h : D.Hom (L.obj X) Y1),
    (homEquiv X Y2) (D.comp v h) = C.comp (R.map v) ((homEquiv X Y1) h)

structure SubcatNatIso {C D : Cat} (P : C.Obj → Prop) (F G : CatFunctor C D) where
  app : ∀ (X : C.Obj), P X → CatIso D (F.obj X) (G.obj X)
  nat : ∀ {X Y : C.Obj} (hX : P X) (hY : P Y) (u : C.Hom X Y),
    D.comp (app Y hY).hom (F.map u) = D.comp (G.map u) (app X hX).hom

/-! ## Path-Groupoid Spaces, Homotopies, and Local Systems -/

structure PathGroupoid where
  Pt : Type
  Path : Pt → Pt → Type
  refl : ∀ x : Pt, Path x x
  trans : ∀ {x y z : Pt}, Path x y → Path y z → Path x z
  symm : ∀ {x y : Pt}, Path x y → Path y x
  refl_trans : ∀ {x y : Pt} (p : Path x y), trans (refl x) p = p
  trans_refl : ∀ {x y : Pt} (p : Path x y), trans p (refl y) = p
  trans_assoc : ∀ {w x y z : Pt} (p : Path w x) (q : Path x y) (r : Path y z),
    trans (trans p q) r = trans p (trans q r)
  symm_trans : ∀ {x y : Pt} (p : Path x y), trans (symm p) p = refl y
  trans_symm : ∀ {x y : Pt} (p : Path x y), trans p (symm p) = refl x

structure PGMap (X Y : PathGroupoid) where
  pt : X.Pt → Y.Pt
  mapPath : ∀ {x y : X.Pt}, X.Path x y → Y.Path (pt x) (pt y)
  map_refl : ∀ x : X.Pt, mapPath (X.refl x) = Y.refl (pt x)
  map_trans : ∀ {x y z : X.Pt} (p : X.Path x y) (q : X.Path y z),
    mapPath (X.trans p q) = Y.trans (mapPath p) (mapPath q)

structure PGHomotopy {X Y : PathGroupoid} (f g : PGMap X Y) where
  track : ∀ x : X.Pt, Y.Path (f.pt x) (g.pt x)
  nat : ∀ {x y : X.Pt} (p : X.Path x y),
    Y.trans (f.mapPath p) (track y) = Y.trans (track x) (g.mapPath p)

structure LocalSystem (X : PathGroupoid) (Coeff : Cat) where
  stalk : X.Pt → Coeff.Obj
  transport : ∀ {x y : X.Pt}, X.Path x y → Coeff.Hom (stalk x) (stalk y)
  transport_refl : ∀ x : X.Pt, transport (X.refl x) = Coeff.id (stalk x)
  transport_trans : ∀ {x y z : X.Pt} (p : X.Path x y) (q : X.Path y z),
    transport (X.trans p q) = Coeff.comp (transport q) (transport p)

structure LocalSystemHom {X : PathGroupoid} {Coeff : Cat}
    (E1 E2 : LocalSystem X Coeff) where
  atPt : ∀ x : X.Pt, Coeff.Hom (E1.stalk x) (E2.stalk x)
  comm : ∀ {x y : X.Pt} (p : X.Path x y),
    Coeff.comp (atPt y) (E1.transport p) = Coeff.comp (E2.transport p) (atPt x)

def pullbackLocalSys {X Y : PathGroupoid} {Coeff : Cat}
    (f : PGMap X Y) (E : LocalSystem Y Coeff) : LocalSystem X Coeff where
  stalk x := E.stalk (f.pt x)
  transport p := E.transport (f.mapPath p)
  transport_refl x :=
    Eq.trans (congrArg E.transport (f.map_refl x)) (E.transport_refl (f.pt x))
  transport_trans p q :=
    Eq.trans (congrArg E.transport (f.map_trans p q))
      (E.transport_trans (f.mapPath p) (f.mapPath q))

def pullbackLocalSysHom {X Y : PathGroupoid} {Coeff : Cat}
    (f : PGMap X Y) {E1 E2 : LocalSystem Y Coeff}
    (u : LocalSystemHom E1 E2) :
    LocalSystemHom (pullbackLocalSys f E1) (pullbackLocalSys f E2) where
  atPt x := u.atPt (f.pt x)
  comm p := u.comm (f.mapPath p)

/-! ## Abelian Group Category for Concrete Sheaf Witnesses -/

structure RawAbGrp where
  car : Type
  zero : car
  add : car → car → car
  neg : car → car

structure AbHom (G H : RawAbGrp) where
  fn : G.car → H.car

def zeroAbGrp : RawAbGrp where
  car := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit

def intAbGrp : RawAbGrp where
  car := Int
  zero := 0
  add := Int.add
  neg := Int.neg

def rawAbCat : Cat.{1} where
  Obj := RawAbGrp
  Hom := AbHom
  id _ := ⟨fun x => x⟩
  comp g f := ⟨fun x => g.fn (f.fn x)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def boolSheafCat : Cat.{1} where
  Obj := Bool → RawAbGrp
  Hom F G := ∀ b : Bool, AbHom (F b) (G b)
  id _ _ := ⟨fun x => x⟩
  comp g f b := ⟨fun x => (g b).fn ((f b).fn x)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def IsLocallyConstantBool (F : Bool → RawAbGrp) : Prop :=
  Nonempty (CatIso rawAbCat (F false) (F true))

def stalkFunctor (b0 : Bool) : CatFunctor boolSheafCat rawAbCat where
  obj F := F b0
  map u := u b0
  map_id _ := rfl
  map_comp _ _ := rfl

def skyscraperObj (b0 : Bool) (A : RawAbGrp) (b : Bool) : RawAbGrp :=
  match b0, b with
  | false, false => A
  | false, true => zeroAbGrp
  | true, false => zeroAbGrp
  | true, true => A

def skyscraperFunctor (b0 : Bool) : CatFunctor rawAbCat boolSheafCat where
  obj := skyscraperObj b0
  map u b :=
    match b0, b with
    | false, false => u
    | false, true => ⟨fun _ => PUnit.unit⟩
    | true, false => ⟨fun _ => PUnit.unit⟩
    | true, true => u
  map_id _ :=
    funext fun b =>
      match b0, b with
      | false, false => rfl
      | false, true => rfl
      | true, false => rfl
      | true, true => rfl
  map_comp _ _ :=
    funext fun b =>
      match b0, b with
      | false, false => rfl
      | false, true => rfl
      | true, false => rfl
      | true, true => rfl

/-! ## Main Theorem Statement -/

def part1_yoneda_homotopy_pushforward_iso : Prop :=
  ∀ (DY DX : Cat.{1}) (LC : DY.Obj → Prop)
    (fPull gPull : CatFunctor DY DX)
    (RfPush RgPush : CatFunctor DX DY),
    Adjunction fPull RfPush →
    Adjunction gPull RgPush →
    SubcatNatIso LC fPull gPull →
    -- (1A) For any E with Rf_*(E), Rg_*(E) ∈ LC, there is a canonical isomorphism Rf_*(E) ≅ Rg_*(E)
    (∃ θ : ∀ (E : DX.Obj), LC (RfPush.obj E) → LC (RgPush.obj E) →
        CatIso DY (RfPush.obj E) (RgPush.obj E),
      -- (1B) Naturality of θ_E with respect to morphisms u : E1 → E2 in DX
      ∀ {E1 E2 : DX.Obj} (u : DX.Hom E1 E2)
        (hf1 : LC (RfPush.obj E1)) (hg1 : LC (RgPush.obj E1))
        (hf2 : LC (RfPush.obj E2)) (hg2 : LC (RgPush.obj E2)),
        DY.comp (θ E2 hf2 hg2).hom (RfPush.map u) =
          DY.comp (RgPush.map u) (θ E1 hf1 hg1).hom)

def part2_homotopy_invariance_of_pullback_on_local_systems : Prop :=
  ∀ (X Y : PathGroupoid) (Coeff : Cat.{1})
    (f g : PGMap X Y) (H : PGHomotopy f g)
    (E : LocalSystem Y Coeff),
    -- Parallel transport along H induces an invertible morphism f^* E ≅ g^* E
    ∃ (toHom : LocalSystemHom (pullbackLocalSys f E) (pullbackLocalSys g E))
      (invHom : LocalSystemHom (pullbackLocalSys g E) (pullbackLocalSys f E)),
      (∀ x : X.Pt, toHom.atPt x = E.transport (H.track x)) ∧
      (∀ x : X.Pt, Coeff.comp (invHom.atPt x) (toHom.atPt x) = Coeff.id (E.stalk (f.pt x))) ∧
      (∀ x : X.Pt, Coeff.comp (toHom.atPt x) (invHom.atPt x) = Coeff.id (E.stalk (g.pt x))) ∧
      -- Naturality in morphisms u : E1 → E2 of local systems on Y
      (∀ (E2 : LocalSystem Y Coeff) (u : LocalSystemHom E E2) (x : X.Pt),
        Coeff.comp ((pullbackLocalSysHom g u).atPt x) (toHom.atPt x) =
          Coeff.comp (E2.transport (H.track x)) ((pullbackLocalSysHom f u).atPt x))

def part3_concrete_positive_and_negative_witnesses : Prop :=
  -- (3A) Concrete positive witness: nontrivial connected path groupoid on Bool with
  -- homotopic maps f = id, g = not, verifying parallel-transport pullback isomorphism
  (∃ (Y : PathGroupoid) (f g : PGMap Y Y) (H : PGHomotopy f g)
     (E : LocalSystem Y rawAbCat),
    Y.Pt = Bool ∧
    f.pt ≠ g.pt ∧
    ∃ (toHom : LocalSystemHom (pullbackLocalSys f E) (pullbackLocalSys g E))
      (invHom : LocalSystemHom (pullbackLocalSys g E) (pullbackLocalSys f E)),
      (∀ x, toHom.atPt x = E.transport (H.track x)) ∧
      (∀ x, rawAbCat.comp (invHom.atPt x) (toHom.atPt x) = rawAbCat.id _) ∧
      (∀ x, rawAbCat.comp (toHom.atPt x) (invHom.atPt x) = rawAbCat.id _)) ∧
  -- (3B) Sharpness of the submersion / local-constancy hypothesis:
  -- skyscraper pushforwards f_* Z and g_* Z at false vs true on Bool satisfy
  -- adjunctions (f^* ⊣ f_*), (g^* ⊣ g_*) and Hom(F, f_* Z) ≃ Hom(F, g_* Z) for all F ∈ LC,
  -- yet f_* Z and g_* Z are NOT isomorphic in boolSheafCat (since neither lies in LC)
  (Nonempty (Adjunction (stalkFunctor false) (skyscraperFunctor false)) ∧
   Nonempty (Adjunction (stalkFunctor true) (skyscraperFunctor true)) ∧
   (∀ F : boolSheafCat.Obj, IsLocallyConstantBool F →
     Nonempty (boolSheafCat.Hom F ((skyscraperFunctor false).obj intAbGrp) ≃
               boolSheafCat.Hom F ((skyscraperFunctor true).obj intAbGrp))) ∧
   ¬ IsLocallyConstantBool ((skyscraperFunctor false).obj intAbGrp) ∧
   ¬ IsLocallyConstantBool ((skyscraperFunctor true).obj intAbGrp) ∧
   IsEmpty (CatIso boolSheafCat
     ((skyscraperFunctor false).obj intAbGrp)
     ((skyscraperFunctor true).obj intAbGrp)))

theorem main :
    part1_yoneda_homotopy_pushforward_iso ∧
    part2_homotopy_invariance_of_pullback_on_local_systems ∧
    part3_concrete_positive_and_negative_witnesses := by
  sorry

end OMA.S_mo_439790
