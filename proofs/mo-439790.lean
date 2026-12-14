import OMAStatements.S_mo_439790
import Mathlib.Tactic

open OMA.S_mo_439790

namespace OMA.P_mo_439790

lemma inv_nat {C : Cat} {A B A' B' : C.Obj} (i : CatIso C A B)
    (j : CatIso C A' B') (a : C.Hom A A') (b : C.Hom B B')
    (h : C.comp j.hom a = C.comp b i.hom) :
    C.comp j.inv b = C.comp a i.inv := by
  calc
    C.comp j.inv b = C.comp (C.comp j.inv b) (C.comp i.hom i.inv) := by rw [i.hom_inv, C.comp_id]
    _ = C.comp j.inv (C.comp (C.comp b i.hom) i.inv) := by simp only [C.assoc]
    _ = C.comp j.inv (C.comp (C.comp j.hom a) i.inv) := by rw [h]
    _ = C.comp (C.comp j.inv j.hom) (C.comp a i.inv) := by simp only [C.assoc]
    _ = C.comp a i.inv := by rw [j.inv_hom, C.id_comp]

def flip {C D : Cat} {P : C.Obj → Prop} {F G : CatFunctor C D}
    (e : SubcatNatIso P F G) : SubcatNatIso P G F where
  app X h := ⟨(e.app X h).inv, (e.app X h).hom, (e.app X h).inv_hom, (e.app X h).hom_inv⟩
  nat hX hY u := inv_nat (e.app _ hX) (e.app _ hY) _ _ (e.nat hX hY u)

def convert {C D : Cat} {P : C.Obj → Prop} {F G : CatFunctor C D}
    {R S : CatFunctor D C} (af : Adjunction F R) (ag : Adjunction G S)
    (e : SubcatNatIso P G F) {X : C.Obj} (hx : P X) {Y : D.Obj}
    (h : C.Hom X (R.obj Y)) : C.Hom X (S.obj Y) :=
  ag.homEquiv X Y (D.comp ((af.homEquiv X Y).symm h) (e.app X hx).hom)

lemma convert_left {C D : Cat} {P : C.Obj → Prop} {F G : CatFunctor C D}
    {R S : CatFunctor D C} (af : Adjunction F R) (ag : Adjunction G S)
    (e : SubcatNatIso P G F) {X Z : C.Obj} (hx : P X) (hz : P Z)
    {Y : D.Obj} (u : C.Hom X Z) (h : C.Hom Z (R.obj Y)) :
    convert af ag e hx (C.comp h u) = C.comp (convert af ag e hz h) u := by
  unfold convert
  rw [← ag.nat_left]
  have hh : (af.homEquiv X Y).symm (C.comp h u) =
      D.comp ((af.homEquiv Z Y).symm h) (F.map u) := by
    apply (af.homEquiv X Y).injective
    rw [af.nat_left]
    simp
  rw [hh, D.assoc, ← e.nat hx hz u, ← D.assoc]

lemma convert_right {C D : Cat} {P : C.Obj → Prop} {F G : CatFunctor C D}
    {R S : CatFunctor D C} (af : Adjunction F R) (ag : Adjunction G S)
    (e : SubcatNatIso P G F) {X : C.Obj} (hx : P X)
    {Y Z : D.Obj} (u : D.Hom Y Z) (h : C.Hom X (R.obj Y)) :
    convert af ag e hx (C.comp (R.map u) h) = C.comp (S.map u) (convert af ag e hx h) := by
  unfold convert
  rw [← ag.nat_right]
  have hh : (af.homEquiv X Z).symm (C.comp (R.map u) h) =
      D.comp u ((af.homEquiv X Y).symm h) := by
    apply (af.homEquiv X Z).injective
    rw [af.nat_right]
    simp
  rw [hh, D.assoc]

lemma convert_cancel {C D : Cat} {P : C.Obj → Prop} {F G : CatFunctor C D}
    {R S : CatFunctor D C} (af : Adjunction F R) (ag : Adjunction G S)
    (e : SubcatNatIso P G F) {X : C.Obj} (hx : P X) {Y : D.Obj}
    (h : C.Hom X (R.obj Y)) :
    convert ag af (flip e) hx (convert af ag e hx h) = h := by
  unfold convert
  rw [Equiv.symm_apply_apply, D.assoc]
  change af.homEquiv X Y (D.comp _ (D.comp (e.app X hx).hom (e.app X hx).inv)) = h
  rw [(e.app X hx).hom_inv, D.comp_id, Equiv.apply_symm_apply]

def pushIso {C D : Cat} {P : C.Obj → Prop} {F G : CatFunctor C D}
    {R S : CatFunctor D C} (af : Adjunction F R) (ag : Adjunction G S)
    (e : SubcatNatIso P F G) (Y : D.Obj) (hr : P (R.obj Y)) (hs : P (S.obj Y)) :
    CatIso C (R.obj Y) (S.obj Y) where
  hom := convert af ag (flip e) hr (C.id _)
  inv := convert ag af e hs (C.id _)
  hom_inv := by
    rw [← convert_left af ag (flip e) hs hr, C.id_comp]
    exact convert_cancel ag af e hs _
  inv_hom := by
    rw [← convert_left ag af e hr hs, C.id_comp]
    exact convert_cancel af ag (flip e) hr _

lemma partOne : part1_yoneda_homotopy_pushforward_iso := by
  intro C D P F G R S af ag e
  refine ⟨pushIso af ag e, ?_⟩
  intro Y Z u hr hg hr' hg'
  change C.comp (convert af ag (flip e) hr' (C.id _)) (R.map u) = _
  rw [← convert_left af ag (flip e) hr hr', C.id_comp]
  rw [← C.comp_id (R.map u), convert_right af ag (flip e) hr]
  rfl

def trackIso {X Y : PathGroupoid} {C : Cat} {f g : PGMap X Y}
    (H : PGHomotopy f g) (E : LocalSystem Y C) (x : X.Pt) :
    CatIso C (E.stalk (f.pt x)) (E.stalk (g.pt x)) where
  hom := E.transport (H.track x)
  inv := E.transport (Y.symm (H.track x))
  hom_inv := by rw [← E.transport_trans, Y.symm_trans, E.transport_refl]
  inv_hom := by rw [← E.transport_trans, Y.trans_symm, E.transport_refl]

lemma trackNat {X Y : PathGroupoid} {C : Cat} {f g : PGMap X Y}
    (H : PGHomotopy f g) (E : LocalSystem Y C) {x y : X.Pt} (p : X.Path x y) :
    C.comp (trackIso H E y).hom (E.transport (f.mapPath p)) =
      C.comp (E.transport (g.mapPath p)) (trackIso H E x).hom := by
  change C.comp (E.transport (H.track y)) _ = C.comp _ (E.transport (H.track x))
  rw [← E.transport_trans, ← E.transport_trans, H.nat]

lemma partTwo : part2_homotopy_invariance_of_pullback_on_local_systems := by
  intro X Y C f g H E
  refine ⟨⟨fun x => (trackIso H E x).hom, fun p => trackNat H E p⟩,
    ⟨fun x => (trackIso H E x).inv, fun {x y} p => inv_nat (trackIso H E x) (trackIso H E y) _ _ (trackNat H E p)⟩,
    fun _ => rfl, fun x => (trackIso H E x).inv_hom,
    fun x => (trackIso H E x).hom_inv, ?_⟩
  intro E2 u x
  exact u.comm (H.track x)

def boolPG : PathGroupoid where
  Pt := Bool
  Path _ _ := Unit
  refl _ := ()
  trans _ _ := ()
  symm _ := ()
  refl_trans _ := Subsingleton.elim _ _
  trans_refl _ := Subsingleton.elim _ _
  trans_assoc _ _ _ := rfl
  symm_trans _ := rfl
  trans_symm _ := rfl

def boolPGMap (f : Bool → Bool) : PGMap boolPG boolPG :=
  ⟨f, fun _ => (), fun _ => rfl, fun _ _ => rfl⟩

def constantLS : LocalSystem boolPG rawAbCat :=
  ⟨fun _ => intAbGrp, fun _ => rawAbCat.id _, fun _ => rfl, fun _ _ => rfl⟩

lemma zero_hom_unique (G : RawAbGrp) (a b : AbHom G zeroAbGrp) : a = b := by
  cases a
  cases b
  congr
  funext x
  exact @Subsingleton.elim PUnit _ _ _

def stalkAdj (b : Bool) : Adjunction (stalkFunctor b) (skyscraperFunctor b) where
  homEquiv F A := by
    cases b
    · exact ⟨fun h c => match c with | false => h | true => ⟨fun _ => PUnit.unit⟩,
        fun h => h false, fun _ => rfl,
        fun h => funext fun c => match c with | false => rfl | true => zero_hom_unique _ _ _⟩
    · exact ⟨fun h c => match c with | false => ⟨fun _ => PUnit.unit⟩ | true => h,
        fun h => h true, fun _ => rfl,
        fun h => funext fun c => match c with | false => zero_hom_unique _ _ _ | true => rfl⟩
  nat_left := by intros; cases b <;> funext c <;> cases c <;> rfl
  nat_right := by intros; cases b <;> funext c <;> cases c <;> rfl

lemma noIntZero (i : CatIso rawAbCat intAbGrp zeroAbGrp) : False := by
  have h (x : Int) : i.inv.fn (i.hom.fn x) = x :=
    congrArg (fun a : AbHom intAbGrp intAbGrp => a.fn x) i.inv_hom
  have he : i.hom.fn (0 : Int) = i.hom.fn (1 : Int) := @Subsingleton.elim PUnit _ _ _
  exact Int.zero_ne_one ((h 0).symm.trans ((congrArg i.inv.fn he).trans (h 1)))

def precompEquiv {C : Cat} {A B Z : C.Obj} (i : CatIso C A B) :
    C.Hom A Z ≃ C.Hom B Z :=
  ⟨fun h => C.comp h i.inv, fun h => C.comp h i.hom,
    fun h => by change C.comp (C.comp h i.inv) i.hom = h
                rw [C.assoc, i.inv_hom, C.comp_id],
    fun h => by change C.comp (C.comp h i.hom) i.inv = h
                rw [C.assoc, i.hom_inv, C.comp_id]⟩

lemma partThree : part3_concrete_positive_and_negative_witnesses := by
  constructor
  · let f := boolPGMap id
    let g := boolPGMap Bool.not
    let H : PGHomotopy f g := ⟨fun _ => (), fun _ => rfl⟩
    refine ⟨boolPG, f, g, H, constantLS, rfl, ?_, ?_⟩
    · intro h
      have hh := congrFun h false
      change false = true at hh
      cases hh
    · obtain ⟨a,b,h₁,h₂,h₃,_⟩ := partTwo boolPG boolPG rawAbCat f g H constantLS
      exact ⟨a,b,h₁,h₂,h₃⟩
  refine ⟨⟨stalkAdj false⟩, ⟨stalkAdj true⟩, ?_, ?_, ?_, ?_⟩
  · intro F ⟨i⟩
    refine ⟨((stalkAdj false).homEquiv F intAbGrp).symm.trans (?_ : AbHom (F false) intAbGrp ≃ AbHom (F true) intAbGrp) |>.trans ((stalkAdj true).homEquiv F intAbGrp)⟩
    exact precompEquiv i
  · rintro ⟨i⟩
    exact noIntZero i
  · rintro ⟨i⟩
    exact noIntZero ⟨i.inv, i.hom, i.inv_hom, i.hom_inv⟩
  · refine ⟨fun i => noIntZero ⟨i.hom false, i.inv false, congrFun i.hom_inv false, congrFun i.inv_hom false⟩⟩

end OMA.P_mo_439790

theorem OMA.solution : type_of% @OMA.S_mo_439790.main :=
  ⟨OMA.P_mo_439790.partOne, OMA.P_mo_439790.partTwo, OMA.P_mo_439790.partThree⟩
