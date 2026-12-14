import OMAStatements.S_mo_262658
import Mathlib

-- Problem: mo-262658
-- Upstream: https://mathoverflow.net/questions/262658
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_262658
open OMA.S_mo_262658

abbrev ab (A : AbGrp) : AddCommGroup A.Carrier :=
  letI : Zero A.Carrier := ⟨A.zero⟩
  letI : Add A.Carrier := ⟨A.add⟩
  letI : Neg A.Carrier := ⟨A.neg⟩
  {
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  neg_add_cancel := A.add_left_neg
  add_comm := A.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec }

local instance (A : AbGrp) : AddCommGroup A.Carrier := ab A

theorem az (A : AbGrp) : A.zero = (0 : A.Carrier) := rfl
theorem aa (A : AbGrp) (x y : A.Carrier) : A.add x y = x + y := rfl
theorem an (A : AbGrp) (x : A.Carrier) : A.neg x = -x := rfl
theorem asub (A : AbGrp) (x y : A.Carrier) : A.sub x y = x - y := by
  exact (sub_eq_add_neg x y).symm


def mkAddHom (A B : AbGrp) (f : A.Carrier → B.Carrier)
    (h : ∀ a b, f (A.add a b) = B.add (f a) (f b)) : A.Carrier →+ B.Carrier where
  toFun := f
  map_add' := h
  map_zero' := by
    have hz : f A.zero = f A.zero + f A.zero := by
      have hh := h A.zero A.zero
      rw [A.zero_add] at hh
      exact hh
    exact (add_left_cancel (show f A.zero + 0 = f A.zero + f A.zero by rw [add_zero]; exact hz)).symm

theorem addMapZero {A B : AbGrp} {f : A.Carrier → B.Carrier}
    (h : ∀ a b, f (A.add a b) = B.add (f a) (f b)) : f A.zero = B.zero :=
  (mkAddHom A B f h).map_zero

theorem addMapNeg {A B : AbGrp} {f : A.Carrier → B.Carrier}
    (h : ∀ a b, f (A.add a b) = B.add (f a) (f b)) (x : A.Carrier) :
    f (A.neg x) = B.neg (f x) :=
  (mkAddHom A B f h).map_neg x

theorem addMapSub {A B : AbGrp} {f : A.Carrier → B.Carrier}
    (h : ∀ a b, f (A.add a b) = B.add (f a) (f b)) (x y : A.Carrier) :
    f (A.sub x y) = B.sub (f x) (f y) :=
  (mkAddHom A B f h).map_sub x y

abbrev prodGrp (A B : AbGrp) : AbGrp where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero,B.zero)
  add p q := (A.add p.1 q.1, B.add p.2 q.2)
  neg p := (A.neg p.1, B.neg p.2)
  add_assoc p q r := Prod.ext (A.add_assoc p.1 q.1 r.1) (B.add_assoc p.2 q.2 r.2)
  zero_add p := Prod.ext (A.zero_add p.1) (B.zero_add p.2)
  add_zero p := Prod.ext (A.add_zero p.1) (B.add_zero p.2)
  add_left_neg p := Prod.ext (A.add_left_neg p.1) (B.add_left_neg p.2)
  add_comm p q := Prod.ext (A.add_comm p.1 q.1) (B.add_comm p.2 q.2)

abbrev sc {R : CRing} (A : RAlg R) (r : R.Carrier) := A.smul r A.one

theorem sc_add {R : CRing} (A : RAlg R) (r s : R.Carrier) :
    sc A (R.add r s) = A.add (sc A r) (sc A s) := A.add_smul .. 
theorem sc_one {R : CRing} (A : RAlg R) : sc A R.one = A.one := A.one_smul _
theorem sc_mul {R : CRing} (A : RAlg R) (r s : R.Carrier) :
    sc A (R.mul r s) = A.mul (sc A r) (sc A s) := by
  unfold sc
  rw [A.smul_mul_assoc, A.one_mul, A.mul_smul]
theorem sc_left {R : CRing} (A : RAlg R) (r : R.Carrier) (a : A.Carrier) :
    A.mul (sc A r) a = A.smul r a := by rw [A.smul_mul_assoc, A.one_mul]
theorem sc_right {R : CRing} (A : RAlg R) (r : R.Carrier) (a : A.Carrier) :
    A.mul a (sc A r) = A.smul r a := by rw [A.mul_smul_comm, A.mul_one]
theorem sc_zero {R : CRing} (A : RAlg R) : sc A R.zero = A.zero :=
  addMapZero (sc_add A)
theorem eps_sc {R : CRing} (A : AugAlg R) (r : R.Carrier) :
    A.eps.toFun (sc A.toRAlg r) = r := by
  rw [A.eps.map_smul, A.eps.map_one]; exact R.mul_one _
theorem act_zero {R : CRing} {A : RAlg R} (M : AMod A) (a : A.Carrier) :
    M.act a M.zero = M.zero := addMapZero (M.act_add a)
theorem zero_act {R : CRing} {A : RAlg R} (M : AMod A) (m : M.Carrier) :
    M.act A.zero m = M.zero := addMapZero (A := A.toAbGrp) (B := M.toAbGrp) (f := fun a => M.act a m) (fun a b => M.add_act a b m)

abbrev sact {R : CRing} {A : RAlg R} (M : AMod A) (r : R.Carrier) (m : M.Carrier) :=
  M.act (sc A r) m

theorem sact_mul {R : CRing} {A : RAlg R} (M : AMod A) (r s : R.Carrier) (m : M.Carrier) :
    sact M (R.mul r s) m = sact M r (sact M s m) := by unfold sact; rw [sc_mul A, M.mul_act]
theorem sact_add {R : CRing} {A : RAlg R} (M : AMod A) (r s : R.Carrier) (m : M.Carrier) :
    sact M (R.add r s) m = M.add (sact M r m) (sact M s m) := by unfold sact; rw [sc_add A, M.add_act]
theorem sact_comm {R : CRing} {A : RAlg R} (M : AMod A) (r : R.Carrier) (a : A.Carrier)
    (m : M.Carrier) : sact M r (M.act a m) = M.act a (sact M r m) := by
  unfold sact
  rw [← M.mul_act, ← M.mul_act, sc_left A, sc_right A]
theorem sact_one {R : CRing} {A : RAlg R} (M : AMod A) (m : M.Carrier) :
    sact M R.one m = m := by unfold sact; rw [sc_one A, M.one_act]
theorem sact_zero {R : CRing} {A : RAlg R} (M : AMod A) (m : M.Carrier) :
    sact M R.zero m = M.zero := by unfold sact; rw [sc_zero A, zero_act]

theorem sact_add_right {R : CRing} {A : RAlg R} (M : AMod A) (r : R.Carrier) (x y : M.Carrier) :
    sact M r (M.add x y) = M.add (sact M r x) (sact M r y) := M.act_add (sc A r) x y

theorem sact_mzero {R : CRing} {A : RAlg R} (M : AMod A) (r : R.Carrier) :
    sact M r M.zero = M.zero := act_zero M _

abbrev derAlg {R : CRing} (A : AugAlg R) (M : AMod A.toRAlg) : RAlg R where
  toAbGrp := prodGrp A.toAbGrp M.toAbGrp
  one := (A.one,M.zero)
  mul p q := (A.mul p.1 q.1, M.add (M.act p.1 q.2) (sact M (A.eps.toFun q.1) p.2))
  smul r p := (A.smul r p.1, sact M r p.2)
  mul_assoc p q r := by
    apply Prod.ext (A.mul_assoc ..)
    change M.add (M.act (A.mul p.1 q.1) r.2)
        (sact M (A.eps.toFun r.1) (M.add (M.act p.1 q.2) (sact M (A.eps.toFun q.1) p.2))) =
      M.add (M.act p.1 (M.add (M.act q.1 r.2) (sact M (A.eps.toFun r.1) q.2)))
        (sact M (A.eps.toFun (A.mul q.1 r.1)) p.2)
    rw [A.eps.map_mul, M.mul_act, M.act_add, sact_add_right, sact_comm]
    change M.add _ _ = M.add _ (sact M (R.mul (A.eps.toFun q.1) (A.eps.toFun r.1)) p.2)
    rw [R.mul_comm, sact_mul]
    rw [M.add_assoc]
  one_mul p := by
    apply Prod.ext (A.one_mul _)
    change M.add (M.act A.one p.2) (sact M (A.eps.toFun p.1) M.zero) = p.2
    rw [M.one_act, sact_mzero, M.add_zero]
  mul_one p := by
    apply Prod.ext (A.mul_one _)
    change M.add (M.act p.1 M.zero) (sact M (A.eps.toFun A.one) p.2) = p.2
    rw [act_zero, A.eps.map_one, sact_one, M.zero_add]
  left_distrib p q r := by
    apply Prod.ext (A.left_distrib ..)
    change M.add (M.act p.1 (M.add q.2 r.2)) (sact M (A.eps.toFun (A.add q.1 r.1)) p.2) = _
    rw [A.eps.map_add]
    change M.add _ (sact M (R.add (A.eps.toFun q.1) (A.eps.toFun r.1)) p.2) = _
    rw [sact_add, M.act_add]
    simp only [aa]
    abel
  right_distrib p q r := by
    apply Prod.ext (A.right_distrib ..)
    change M.add (M.act (A.add p.1 q.1) r.2) (sact M (A.eps.toFun r.1) (M.add p.2 q.2)) = _
    rw [M.add_act, sact_add_right]
    simp only [aa]
    abel
  smul_add r p q := Prod.ext (A.smul_add ..) (M.act_add ..)
  add_smul r s p := Prod.ext (A.add_smul ..) (sact_add M ..)
  mul_smul r s p := Prod.ext (A.mul_smul ..) (sact_mul M ..)
  one_smul p := Prod.ext (A.one_smul _) (sact_one M _)
  smul_mul_assoc r p q := by
    apply Prod.ext (A.smul_mul_assoc ..)
    change M.add (M.act (A.smul r p.1) q.2) (sact M (A.eps.toFun q.1) (sact M r p.2)) =
      sact M r (M.add (M.act p.1 q.2) (sact M (A.eps.toFun q.1) p.2))
    rw [sact_add_right, sact_comm M (A.eps.toFun q.1)]
    unfold sact
    rw [← M.mul_act, ← M.mul_act]
    simp only [sc_left A.toRAlg]
  mul_smul_comm r p q := by
    apply Prod.ext (A.mul_smul_comm ..)
    change M.add (M.act p.1 (sact M r q.2)) (sact M (A.eps.toFun (A.smul r q.1)) p.2) =
      sact M r (M.add (M.act p.1 q.2) (sact M (A.eps.toFun q.1) p.2))
    rw [A.eps.map_smul]
    change M.add _ (sact M (R.mul r (A.eps.toFun q.1)) p.2) = _
    rw [sact_add_right, sact_mul, sact_comm M r p.1]


theorem eps_add {R : CRing} (A : AugAlg R) (a b : A.Carrier) :
    A.eps.toFun (A.add a b) = R.add (A.eps.toFun a) (A.eps.toFun b) := A.eps.map_add a b

theorem eps_sub {R : CRing} (A : AugAlg R) (a b : A.Carrier) :
    A.eps.toFun (A.sub a b) = R.sub (A.eps.toFun a) (A.eps.toFun b) :=
  addMapSub (eps_add A) a b

abbrev delta {R : CRing} (A : AugAlg R) (a : A.Carrier) : (augIdeal A).Carrier :=
  ⟨A.sub a (sc A.toRAlg (A.eps.toFun a)), by
    rw [eps_sub, eps_sc]
    simp only [asub, az, sub_self]⟩

theorem delta_I {R : CRing} (A : AugAlg R) (a : (augIdeal A).Carrier) : delta A a.1 = a := by
  apply Subtype.ext
  change A.sub a.1 (sc A.toRAlg (A.eps.toFun a.1)) = a.1
  rw [a.2, sc_zero A.toRAlg]
  simp only [asub, az, sub_zero]

theorem delta_add {R : CRing} (A : AugAlg R) (a b : A.Carrier) :
    delta A (A.add a b) = (augIdeal A).add (delta A a) (delta A b) := by
  apply Subtype.ext
  change A.sub (A.add a b) (sc A.toRAlg (A.eps.toFun (A.add a b))) =
    A.add (A.sub a (sc A.toRAlg (A.eps.toFun a))) (A.sub b (sc A.toRAlg (A.eps.toFun b)))
  rw [eps_add, sc_add A.toRAlg]
  simp only [asub, aa]
  abel

theorem delta_one {R : CRing} (A : AugAlg R) : delta A A.one = (augIdeal A).zero := by
  apply Subtype.ext
  change A.sub A.one (sc A.toRAlg (A.eps.toFun A.one)) = A.zero
  rw [A.eps.map_one, sc_one A.toRAlg]
  simp only [asub, az, sub_self]

theorem delta_smul {R : CRing} (A : AugAlg R) (r : R.Carrier) (a : A.Carrier) :
    delta A (A.smul r a) = (augIdeal A).act (sc A.toRAlg r) (delta A a) := by
  apply Subtype.ext
  change A.sub (A.smul r a) (sc A.toRAlg (A.eps.toFun (A.smul r a))) =
    A.mul (sc A.toRAlg r) (A.sub a (sc A.toRAlg (A.eps.toFun a)))
  rw [A.eps.map_smul]
  change A.sub (A.smul r a) (sc A.toRAlg (R.mul r (A.eps.toFun a))) = _
  rw [sc_mul A.toRAlg, addMapSub (A.left_distrib (sc A.toRAlg r))]
  simp only [sc_left A.toRAlg]

theorem delta_mul {R : CRing} (A : AugAlg R) (a b : A.Carrier) :
    delta A (A.mul a b) =
      (augIdeal A).add ((augIdeal A).act a (delta A b))
        ((augIdeal A).act (sc A.toRAlg (A.eps.toFun b)) (delta A a)) := by
  apply Subtype.ext
  change A.sub (A.mul a b) (sc A.toRAlg (A.eps.toFun (A.mul a b))) =
    A.add (A.mul a (A.sub b (sc A.toRAlg (A.eps.toFun b))))
      (A.mul (sc A.toRAlg (A.eps.toFun b)) (A.sub a (sc A.toRAlg (A.eps.toFun a))))
  rw [A.eps.map_mul]
  change A.sub (A.mul a b) (sc A.toRAlg (R.mul (A.eps.toFun a) (A.eps.toFun b))) = _
  rw [R.mul_comm, sc_mul A.toRAlg, addMapSub (A.left_distrib a),
    addMapSub (A.left_distrib (sc A.toRAlg (A.eps.toFun b)))]
  simp only [sc_left A.toRAlg, sc_right A.toRAlg]
  simp only [asub, aa]
  abel

def graph {R : CRing} (A : AugAlg R) (M : AMod A.toRAlg) (f : AModHom (augIdeal A) M) :
    RAlgHom A.toRAlg (derAlg A M) where
  toFun a := (a, f.toFun (delta A a))
  map_add a b := Prod.ext rfl (by
    change f.toFun (delta A (A.add a b)) = M.add (f.toFun (delta A a)) (f.toFun (delta A b))
    rw [delta_add, f.map_add])
  map_one := Prod.ext rfl (by
    change f.toFun (delta A A.one) = M.zero
    rw [delta_one]; exact addMapZero f.map_add)
  map_mul a b := Prod.ext rfl (by
    change f.toFun (delta A (A.mul a b)) =
      M.add (M.act a (f.toFun (delta A b))) (sact M (A.eps.toFun b) (f.toFun (delta A a)))
    rw [delta_mul, f.map_add, f.map_act, f.map_act])
  map_smul r a := Prod.ext rfl (by
    change f.toFun (delta A (A.smul r a)) = sact M r (f.toFun (delta A a))
    rw [delta_smul, f.map_act])

def firstHom {R : CRing} (A : AugAlg R) (M : AMod A.toRAlg)
    (h : RAlgHom A.toRAlg (derAlg A M)) : RAlgHom A.toRAlg A.toRAlg where
  toFun a := (h.toFun a).1
  map_add a b := congrArg Prod.fst (h.map_add a b)
  map_one := congrArg Prod.fst h.map_one
  map_mul a b := congrArg Prod.fst (h.map_mul a b)
  map_smul r a := congrArg Prod.fst (h.map_smul r a)

def idAlg {R : CRing} (A : RAlg R) : RAlgHom A A where
  toFun := id
  map_add := fun _ _ => rfl
  map_one := rfl
  map_mul := fun _ _ => rfl
  map_smul := fun _ _ => rfl

def fromGraph {R : CRing} (A : AugAlg R) (M : AMod A.toRAlg)
    (h : RAlgHom A.toRAlg (derAlg A M)) (hh : ∀ a, (h.toFun a).1 = a) :
    AModHom (augIdeal A) M where
  toFun a := (h.toFun a.1).2
  map_add a b := congrArg Prod.snd (h.map_add a.1 b.1)
  map_act a b := by
    change (h.toFun (A.mul a b.1)).2 = M.act a (h.toFun b.1).2
    have he := congrArg Prod.snd (h.map_mul a b.1)
    change (h.toFun (A.mul a b.1)).2 =
      M.add (M.act (h.toFun a).1 (h.toFun b.1).2)
        (sact M (A.eps.toFun (h.toFun b.1).1) (h.toFun a).2) at he
    rw [hh, hh, b.2, sact_zero, M.add_zero] at he
    exact he

theorem hom_ext {R : CRing} {A : RAlg R} {M N : AMod A}
    {f g : AModHom M N} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; exact funext h

theorem lieder_ext {R : CRing} {g : LieAlg R} {U : EnvAlg R g} {M : AMod U.alg.toRAlg}
    {f h : LieDer U M} (e : ∀ x, f.toFun x = h.toFun x) : f = h := by
  cases f; cases h; congr; exact funext e

theorem grpder_ext {R : CRing} {G : Grp} {RG : GroupAlg R G} {M : AMod RG.alg.toRAlg}
    {f h : GrpDer RG M} (e : ∀ x, f.toFun x = h.toFun x) : f = h := by
  cases f; cases h; congr; exact funext e


theorem lieBij {R : CRing} (g : LieAlg R) (U : EnvAlg R g) (M : AMod U.alg.toRAlg) :
    Function.Bijective (modHomToLieDer U M) := by
  constructor
  · intro f h hh
    have eq : graph U.alg M f = graph U.alg M h := U.lift_uniq _ _ _ (fun x => by
      have e := congrArg (fun d : LieDer U M => d.toFun x) hh
      change f.toFun ⟨U.iota x, U.eps_iota x⟩ = h.toFun ⟨U.iota x, U.eps_iota x⟩ at e
      change (U.iota x, f.toFun (delta U.alg (U.iota x))) = (U.iota x, h.toFun (delta U.alg (U.iota x)))
      apply Prod.ext
      · rfl
      change f.toFun (delta U.alg (U.iota x)) = h.toFun (delta U.alg (U.iota x))
      rw [delta_I U.alg ⟨U.iota x, U.eps_iota x⟩]
      exact e)
    apply hom_ext
    intro x
    have e := congrArg (fun k : RAlgHom U.alg.toRAlg (derAlg U.alg M) => (k.toFun x.1).2) eq
    change f.toFun (delta U.alg x.1) = h.toFun (delta U.alg x.1) at e
    rw [delta_I U.alg x] at e
    exact e
  · intro d
    let f : g.Carrier → (derAlg U.alg M).Carrier := fun x => (U.iota x,d.toFun x)
    have ha : ∀ x y, f (g.add x y) = (derAlg U.alg M).add (f x) (f y) :=
      fun x y => Prod.ext (U.iota_add x y) (d.map_add x y)
    have hs : ∀ r x, f (g.smul r x) = (derAlg U.alg M).smul r (f x) :=
      fun r x => Prod.ext (U.iota_smul r x) (d.map_smul r x)
    have hb : ∀ x y, f (g.bracket x y) =
        (derAlg U.alg M).sub ((derAlg U.alg M).mul (f x) (f y)) ((derAlg U.alg M).mul (f y) (f x)) := by
      intro x y
      apply Prod.ext (U.iota_bracket x y)
      change d.toFun (g.bracket x y) =
        M.sub (M.add (M.act (U.iota x) (d.toFun y)) (sact M (U.alg.eps.toFun (U.iota y)) (d.toFun x)))
          (M.add (M.act (U.iota y) (d.toFun x)) (sact M (U.alg.eps.toFun (U.iota x)) (d.toFun y)))
      rw [U.eps_iota, U.eps_iota, sact_zero, sact_zero, M.add_zero, M.add_zero, d.map_bracket]
    let h := U.lift _ f ha hs hb
    have hi : ∀ x, h.toFun (U.iota x) = f x := U.lift_iota _ f ha hs hb
    have eq : firstHom U.alg M h = idAlg U.alg.toRAlg :=
      U.lift_uniq _ _ _ (fun x => congrArg Prod.fst (hi x))
    have hh : ∀ a, (h.toFun a).1 = a := fun a =>
      congrArg (fun k : RAlgHom U.alg.toRAlg U.alg.toRAlg => k.toFun a) eq
    refine ⟨fromGraph U.alg M h hh, lieder_ext ?_⟩
    intro x
    exact congrArg Prod.snd (hi x)

theorem grpBij {R : CRing} (G : Grp) (U : GroupAlg R G) (M : AMod U.alg.toRAlg) :
    Function.Bijective (modHomToGrpDer U M) := by
  have dgen : ∀ x, delta U.alg (U.iota x) = grpAugGen U x := by
    intro x; apply Subtype.ext
    change U.alg.sub (U.iota x) (sc U.alg.toRAlg (U.alg.eps.toFun (U.iota x))) = U.alg.sub (U.iota x) U.alg.one
    rw [U.eps_iota, sc_one U.alg.toRAlg]
  constructor
  · intro f h hh
    have eq : graph U.alg M f = graph U.alg M h := U.lift_uniq _ _ _ (fun x => by
      have e := congrArg (fun d : GrpDer U M => d.toFun x) hh
      change f.toFun (grpAugGen U x) = h.toFun (grpAugGen U x) at e
      change (U.iota x, f.toFun (delta U.alg (U.iota x))) = (U.iota x, h.toFun (delta U.alg (U.iota x)))
      apply Prod.ext
      · rfl
      change f.toFun (delta U.alg (U.iota x)) = h.toFun (delta U.alg (U.iota x))
      rw [dgen]
      exact e)
    apply hom_ext
    intro x
    have e := congrArg (fun k : RAlgHom U.alg.toRAlg (derAlg U.alg M) => (k.toFun x.1).2) eq
    change f.toFun (delta U.alg x.1) = h.toFun (delta U.alg x.1) at e
    rw [delta_I U.alg x] at e
    exact e
  · intro d
    let f : G.Carrier → (derAlg U.alg M).Carrier := fun x => (U.iota x,d.toFun x)
    have h1 : f G.one = (derAlg U.alg M).one := by
      apply Prod.ext U.iota_one
      change d.toFun G.one = M.zero
      have h := d.map_mul G.one G.one
      rw [G.one_mul, U.iota_one, M.one_act] at h
      have he : d.toFun G.one = d.toFun G.one + d.toFun G.one := h
      exact (add_left_cancel (show d.toFun G.one + 0 = d.toFun G.one + d.toFun G.one by rw [add_zero]; exact he)).symm
    have hm : ∀ x y, f (G.mul x y) = (derAlg U.alg M).mul (f x) (f y) := by
      intro x y
      apply Prod.ext (U.iota_mul x y)
      change d.toFun (G.mul x y) =
        M.add (M.act (U.iota x) (d.toFun y)) (sact M (U.alg.eps.toFun (U.iota y)) (d.toFun x))
      rw [U.eps_iota, sact_one, d.map_mul, M.add_comm]
    let h := U.lift _ f h1 hm
    have hi : ∀ x, h.toFun (U.iota x) = f x := U.lift_iota _ f h1 hm
    have eq : firstHom U.alg M h = idAlg U.alg.toRAlg :=
      U.lift_uniq _ _ _ (fun x => congrArg Prod.fst (hi x))
    have hh : ∀ a, (h.toFun a).1 = a := fun a =>
      congrArg (fun k : RAlgHom U.alg.toRAlg U.alg.toRAlg => k.toFun a) eq
    refine ⟨fromGraph U.alg M h hh, grpder_ext ?_⟩
    intro x
    change (h.toFun (U.alg.sub (U.iota x) U.alg.one)).2 = d.toFun x
    rw [addMapSub h.map_add, h.map_one, hi]
    change M.sub (d.toFun x) M.zero = d.toFun x
    simp only [asub, az, sub_zero]

def evalHom {R : CRing} (A : RAlg R) (M : AMod A) (m : M.Carrier) :
    AModHom (freeAMod A) M where
  toFun a := M.act a m
  map_add a b := M.add_act a b m
  map_act a b := M.mul_act a b m

theorem eval_eq {R : CRing} (A : RAlg R) (M : AMod A)
    (h : AModHom (freeAMod A) M) (a : A.Carrier) :
    h.toFun a = M.act a (h.toFun A.one) := by
  have e := h.map_act a A.one
  change h.toFun (A.mul a A.one) = _ at e
  rw [A.mul_one] at e
  exact e

theorem lieInner {R : CRing} (g : LieAlg R) (U : EnvAlg R g) (M : AMod U.alg.toRAlg)
    (f : AModHom (augIdeal U.alg) M) :
    IsInnerLieDer (modHomToLieDer U M f) ↔
      ∃ h : AModHom (freeAMod U.alg.toRAlg) M, ∀ x : (augIdeal U.alg).Carrier, f.toFun x = h.toFun x.1 := by
  constructor
  · rintro ⟨m, hm⟩
    let h := AModHom.comp (augIncl U.alg) (evalHom U.alg.toRAlg M m)
    have eq : f = h := (lieBij g U M).1 (lieder_ext hm)
    exact ⟨evalHom U.alg.toRAlg M m, fun x => congrArg (fun k => k.toFun x) eq⟩
  · rintro ⟨h, hh⟩
    refine ⟨h.toFun U.alg.one, fun x => ?_⟩
    exact (hh ⟨U.iota x, U.eps_iota x⟩).trans (eval_eq U.alg.toRAlg M h _)

theorem grpInner {R : CRing} (G : Grp) (U : GroupAlg R G) (M : AMod U.alg.toRAlg)
    (f : AModHom (augIdeal U.alg) M) :
    IsInnerGrpDer (modHomToGrpDer U M f) ↔
      ∃ h : AModHom (freeAMod U.alg.toRAlg) M, ∀ x : (augIdeal U.alg).Carrier, f.toFun x = h.toFun x.1 := by
  have ev : ∀ (m : M.Carrier) x, (evalHom U.alg.toRAlg M m).toFun (grpAugGen U x).1 =
      M.sub (M.act (U.iota x) m) m := by
    intro m x
    change M.act (U.alg.sub (U.iota x) U.alg.one) m = _
    rw [addMapSub (A := U.alg.toAbGrp) (B := M.toAbGrp) (f := fun a => M.act a m)
      (fun a b => M.add_act a b m), M.one_act]
  constructor
  · rintro ⟨m, hm⟩
    let h := AModHom.comp (augIncl U.alg) (evalHom U.alg.toRAlg M m)
    have eq : f = h := (grpBij G U M).1 (grpder_ext (fun x => (hm x).trans (ev m x).symm))
    exact ⟨evalHom U.alg.toRAlg M m, fun x => congrArg (fun k => k.toFun x) eq⟩
  · rintro ⟨h, hh⟩
    refine ⟨h.toFun U.alg.one, fun x => ?_⟩
    exact (hh (grpAugGen U x)).trans ((eval_eq U.alg.toRAlg M h _).trans (ev _ x))


theorem quotientBij {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (hf : Function.Bijective f) (hrel : ∀ x y, r x y ↔ s (f x) (f y))
    (qf : Quot r → Quot s) (hq : ∀ x, qf (Quot.mk r x) = Quot.mk s (f x)) :
    Function.Bijective qf := by
  classical
  let e := Equiv.ofBijective f hf
  have he : ∀ x, e x = f x := fun _ => rfl
  let qi : Quot s → Quot r := Quot.lift (fun y => Quot.mk r (e.symm y)) (fun a b hab =>
    Quot.sound ((hrel _ _).mpr (by
      rw [← he, ← he, e.apply_symm_apply, e.apply_symm_apply]; exact hab)))
  constructor
  · have hl : Function.LeftInverse qi qf := by
      intro q; induction q using Quot.ind with
      | mk x =>
        rw [hq]
        change Quot.mk r (e.symm (f x)) = Quot.mk r x
        rw [← he, e.symm_apply_apply]
    exact hl.injective
  · intro q; induction q using Quot.ind with
    | mk y =>
      obtain ⟨x, hx⟩ := hf.2 y
      exact ⟨Quot.mk r x, (hq x).trans (congrArg (Quot.mk s) hx)⟩

def homAugCocycle {R : CRing} (A : AugAlg R) (P : Resolution (augIdeal A)) (M : AMod A.toRAlg)
    (f : AModHom (augIdeal A) M) : ResCocycle (spliceResolution A P) M 1 :=
  ⟨AModHom.comp P.aug f, fun x => by
    change f.toFun (P.aug.toFun ((P.d 0).toFun x)) = M.zero
    rw [(P.exact_zero _).mpr ⟨x, rfl⟩]
    exact addMapZero f.map_add⟩

theorem homAugCocycleBij {R : CRing} (A : AugAlg R) (P : Resolution (augIdeal A)) (M : AMod A.toRAlg) :
    Function.Bijective (homAugCocycle A P M) := by
  constructor
  · intro f g h
    apply hom_ext
    intro x
    have e := congrArg (fun k : ResCocycle (spliceResolution A P) M 1 =>
      k.1.toFun (P.aug_sec x)) h
    change f.toFun (P.aug.toFun (P.aug_sec x)) = g.toFun (P.aug.toFun (P.aug_sec x)) at e
    rw [P.aug_sec_eq] at e
    exact e
  · intro h
    let f : AModHom (P.obj 0) M := h.1
    have hzero : ∀ x : (P.obj 0).Carrier, P.aug.toFun x = (augIdeal A).zero → f.toFun x = M.zero := by
      intro x hx
      obtain ⟨y, hy⟩ := (P.exact_zero x).mp hx
      rw [← hy]
      exact h.2 y
    have hfiber : ∀ x y : (P.obj 0).Carrier, P.aug.toFun x = P.aug.toFun y → f.toFun x = f.toFun y := by
      intro x y hxy
      have hz := hzero ((P.obj 0).sub x y) (by
        rw [addMapSub P.aug.map_add, hxy]
        simp only [asub, az, sub_self]
        rfl)
      rw [addMapSub f.map_add] at hz
      simp only [asub, az, sub_eq_zero] at hz
      exact hz
    let psi : AModHom (augIdeal A) M :=
      { toFun := fun x => f.toFun (P.aug_sec x)
        map_add := fun x y => by
          rw [← f.map_add]
          apply hfiber
          rw [P.aug_sec_eq, P.aug.map_add, P.aug_sec_eq, P.aug_sec_eq]
        map_act := fun a x => by
          rw [← f.map_act]
          apply hfiber
          rw [P.aug_sec_eq, P.aug.map_act, P.aug_sec_eq] }
    refine ⟨psi, Subtype.ext (hom_ext ?_)⟩
    intro x
    change f.toFun (P.aug_sec (P.aug.toFun x)) = f.toFun x
    apply hfiber
    exact P.aug_sec_eq _

theorem homAugBij {R : CRing} (A : AugAlg R) (P : Resolution (augIdeal A)) (M : AMod A.toRAlg) :
    Function.Bijective (homAugToExt1 A P M) := by
  refine quotientBij (homAugCocycle A P M) (homAugCocycleBij A P M) ?_ _ (fun _ => rfl)
  intro f g
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h, fun x => hh (P.aug.toFun x)⟩
  · rintro ⟨h, hh⟩
    refine ⟨h, fun x => ?_⟩
    have he := hh (P.aug_sec x)
    change M.sub (f.toFun (P.aug.toFun (P.aug_sec x))) (g.toFun (P.aug.toFun (P.aug_sec x))) =
      h.toFun (P.aug.toFun (P.aug_sec x)).1 at he
    rw [P.aug_sec_eq] at he
    exact he

theorem shiftBij {R : CRing} (A : AugAlg R) (P : Resolution (augIdeal A)) (M : AMod A.toRAlg) (n : Nat) :
    Function.Bijective (shiftExtMap A P M n) := by
  have h : ∀ q : ResExt P M n, shiftExtMap A P M n q = q := by
    intro q; induction q using Quot.ind; rfl
  constructor
  · intro x y e
    rw [h, h] at e
    exact e
  · intro q
    exact ⟨q, h q⟩


theorem grpActZero {G : Grp} (M : GrpMod G) (g : G.Carrier) : M.act g M.zero = M.zero :=
  addMapZero (M.act_add g)

theorem grpNormal {G : Grp} {M : GrpMod G} (E : GrpExt G M) (p q : M.Carrier × G.Carrier) :
    E.mul p q = (M.add (M.add p.1 (M.act p.2 q.1)) (grpExtToCocycleFun E p.2 q.2), G.mul p.2 q.2) :=
  E.normal_mul p.1 q.1 p.2 q.2

theorem grpCurvPair {G : Grp} {M : GrpMod G} (E : GrpExt G M) (x y : G.Carrier) :
    E.mul (M.zero,x) (M.zero,y) = (grpExtToCocycleFun E x y, G.mul x y) :=
  Prod.ext rfl (E.proj_mul _ _)

def grpCurv {G : Grp} {M : GrpMod G} (E : GrpExt G M) : GrpCocycle2 G M where
  toFun := grpExtToCocycleFun E
  norm_left x := congrArg Prod.fst (E.one_mul (M.zero,x))
  norm_right x := congrArg Prod.fst (E.mul_one (M.zero,x))
  cocycle x y z := by
    have h := E.mul_assoc (M.zero,x) (M.zero,y) (M.zero,z)
    rw [grpCurvPair E x y, grpCurvPair E y z] at h
    have h1 := congrArg Prod.fst h
    rw [grpNormal E (grpExtToCocycleFun E x y, G.mul x y) (M.zero,z),
        grpNormal E (M.zero,x) (grpExtToCocycleFun E y z, G.mul y z)] at h1
    change M.add (M.add (grpExtToCocycleFun E x y) (M.act (G.mul x y) M.zero))
        (grpExtToCocycleFun E (G.mul x y) z) =
      M.add (M.add M.zero (M.act x (grpExtToCocycleFun E y z))) (grpExtToCocycleFun E x (G.mul y z)) at h1
    rw [grpActZero, M.add_zero, M.zero_add] at h1
    exact h1.symm

def grpFromCurv {G : Grp} {M : GrpMod G} (w : GrpCocycle2 G M) : GrpExt G M where
  mul p q := (M.add (M.add p.1 (M.act p.2 q.1)) (w.toFun p.2 q.2), G.mul p.2 q.2)
  one_mul p := by
    apply Prod.ext
    · change M.add (M.add M.zero (M.act G.one p.1)) (w.toFun G.one p.2) = p.1
      rw [M.one_act, M.zero_add, w.norm_left, M.add_zero]
    · exact G.one_mul _
  mul_one p := by
    apply Prod.ext
    · change M.add (M.add p.1 (M.act p.2 M.zero)) (w.toFun p.2 G.one) = p.1
      rw [grpActZero, M.add_zero, w.norm_right, M.add_zero]
    · exact G.mul_one _
  proj_mul := fun _ _ => rfl
  normal_mul m n x y := by
    apply Prod.ext
    · change M.add (M.add m (M.act x n)) (w.toFun x y) =
        M.add (M.add m (M.act x n)) (M.add (M.add M.zero (M.act x M.zero)) (w.toFun x y))
      rw [grpActZero, M.zero_add, M.zero_add]
    · rfl
  mul_assoc p q r := by
    apply Prod.ext
    · change M.add (M.add (M.add (M.add p.1 (M.act p.2 q.1)) (w.toFun p.2 q.2))
        (M.act (G.mul p.2 q.2) r.1)) (w.toFun (G.mul p.2 q.2) r.2) =
      M.add (M.add p.1 (M.act p.2 (M.add (M.add q.1 (M.act q.2 r.1)) (w.toFun q.2 r.2))))
        (w.toFun p.2 (G.mul q.2 r.2))
      rw [M.mul_act, M.act_add, M.act_add]
      have h := w.cocycle p.2 q.2 r.2
      simp only [aa] at h ⊢
      calc
        _ = (p.1 + M.act p.2 q.1 + M.act p.2 (M.act q.2 r.1)) +
            (w.toFun p.2 q.2 + w.toFun (G.mul p.2 q.2) r.2) := by abel
        _ = _ := by rw [← h]; abel
    · exact G.mul_assoc _ _ _

theorem grpCocycleExt {G : Grp} {M : GrpMod G} {w v : GrpCocycle2 G M}
    (h : ∀ x y, w.toFun x y = v.toFun x y) : w = v := by
  cases w; cases v; congr; exact funext (fun x => funext (h x))

theorem grpExtensionExt {G : Grp} {M : GrpMod G} {E F : GrpExt G M}
    (h : ∀ x y, E.mul x y = F.mul x y) : E = F := by
  cases E; cases F; congr; exact funext (fun x => funext (h x))

theorem grpCurvBij (G : Grp) (M : GrpMod G) : Function.Bijective (@grpCurv G M) := by
  constructor
  · intro E F h
    apply grpExtensionExt
    intro p q
    rw [grpNormal E, grpNormal F]
    have hh := congrArg (fun w : GrpCocycle2 G M => w.toFun p.2 q.2) h
    exact congrArg (fun m => (M.add (M.add p.1 (M.act p.2 q.1)) m, G.mul p.2 q.2)) hh
  · intro w
    refine ⟨grpFromCurv w, grpCocycleExt ?_⟩
    intro x y
    change M.add (M.add M.zero (M.act x M.zero)) (w.toFun x y) = w.toFun x y
    rw [grpActZero, M.zero_add, M.zero_add]

theorem grpRel {G : Grp} {M : GrpMod G} (E F : GrpExt G M) :
    GrpExtEquiv E F ↔ GrpCohom2 (grpCurv E) (grpCurv F) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, fun x y => ?_⟩
    have h := ha (M.zero,x) (M.zero,y)
    change (M.add (E.mul (M.zero,x) (M.zero,y)).1 (a.toFun (E.mul (M.zero,x) (M.zero,y)).2),
      (E.mul (M.zero,x) (M.zero,y)).2) = F.mul (M.add M.zero (a.toFun x),x) (M.add M.zero (a.toFun y),y) at h
    rw [grpCurvPair E, M.zero_add, M.zero_add, grpNormal F] at h
    have hh := congrArg Prod.fst h
    change M.add (grpExtToCocycleFun E x y) (a.toFun (G.mul x y)) =
      M.add (M.add (a.toFun x) (M.act x (a.toFun y))) (grpExtToCocycleFun F x y) at hh
    change M.sub (grpExtToCocycleFun E x y) (grpExtToCocycleFun F x y) =
      M.sub (M.add (M.act x (a.toFun y)) (a.toFun x)) (a.toFun (G.mul x y))
    simp only [aa, asub] at hh ⊢
    calc
      _ = (grpExtToCocycleFun E x y + a.toFun (G.mul x y)) -
          (grpExtToCocycleFun F x y + a.toFun (G.mul x y)) := by abel
      _ = _ := by rw [hh]; abel
  · rintro ⟨a, ha⟩
    refine ⟨a, fun p q => ?_⟩
    have h := ha p.2 q.2
    change M.sub (grpExtToCocycleFun E p.2 q.2) (grpExtToCocycleFun F p.2 q.2) =
      M.sub (M.add (M.act p.2 (a.toFun q.2)) (a.toFun p.2)) (a.toFun (G.mul p.2 q.2)) at h
    change (M.add (E.mul p q).1 (a.toFun (E.mul p q).2), (E.mul p q).2) =
      F.mul (M.add p.1 (a.toFun p.2), p.2) (M.add q.1 (a.toFun q.2), q.2)
    rw [grpNormal E, grpNormal F]
    apply Prod.ext
    · change M.add (M.add (M.add p.1 (M.act p.2 q.1)) (grpExtToCocycleFun E p.2 q.2)) (a.toFun (G.mul p.2 q.2)) =
        M.add (M.add (M.add p.1 (a.toFun p.2)) (M.act p.2 (M.add q.1 (a.toFun q.2)))) (grpExtToCocycleFun F p.2 q.2)
      rw [M.act_add]
      simp only [aa, asub] at h ⊢
      calc
        _ = (p.1 + M.act p.2 q.1 + grpExtToCocycleFun F p.2 q.2 + a.toFun (G.mul p.2 q.2)) +
            (grpExtToCocycleFun E p.2 q.2 - grpExtToCocycleFun F p.2 q.2) := by abel
        _ = _ := by rw [h]; abel
    · rfl

def grpClassMap {G : Grp} {M : GrpMod G} : GrpExtClass G M → GrpH2 G M :=
  Quot.lift (fun E => Quot.mk _ (grpCurv E)) (fun E F h => Quot.sound ((grpRel E F).mp h))

theorem grpClassBij (G : Grp) (M : GrpMod G) : Function.Bijective (@grpClassMap G M) :=
  quotientBij _ (grpCurvBij G M) grpRel _ (fun _ => rfl)


theorem alternatingSkew (A B : AbGrp) (f : A.Carrier → A.Carrier → B.Carrier)
    (ha : ∀ x y z, f (A.add x y) z = B.add (f x z) (f y z))
    (hb : ∀ x y z, f x (A.add y z) = B.add (f x y) (f x z))
    (halt : ∀ x, f x x = B.zero) (x y : A.Carrier) :
    f x y = B.neg (f y x) := by
  have h := halt (A.add x y)
  rw [ha, hb, hb, halt x, halt y, B.zero_add, B.add_zero] at h
  change f x y + f y x = 0 at h
  exact eq_neg_of_add_eq_zero_left h

theorem lieActZero {R : CRing} {g : LieAlg R} (M : LieMod g) (x : g.Carrier) :
    M.act x M.zero = M.zero := addMapZero (M.act_add_right x)
theorem lieZeroAct {R : CRing} {g : LieAlg R} (M : LieMod g) (m : M.Carrier) :
    M.act g.zero m = M.zero :=
  addMapZero (A := g.toAbGrp) (B := M.toAbGrp) (f := fun x => M.act x m) (fun x y => M.act_add_left x y m)
theorem lieActSub {R : CRing} {g : LieAlg R} (M : LieMod g) (x : g.Carrier) (m n : M.Carrier) :
    M.act x (M.sub m n) = M.sub (M.act x m) (M.act x n) :=
  addMapSub (M.act_add_right x) m n
theorem lieSmulZero {R : CRing} {g : LieAlg R} (M : LieMod g) (r : R.Carrier) :
    M.smul r M.zero = M.zero := addMapZero (M.smul_add r)
theorem lieSmulSub {R : CRing} {g : LieAlg R} (M : LieMod g) (r : R.Carrier) (m n : M.Carrier) :
    M.smul r (M.sub m n) = M.sub (M.smul r m) (M.smul r n) := addMapSub (M.smul_add r) m n

theorem bracketZeroRight {R : CRing} (g : LieAlg R) (x : g.Carrier) :
    g.bracket x g.zero = g.zero := addMapZero (g.bracket_add_right x)
theorem bracketZeroLeft {R : CRing} (g : LieAlg R) (x : g.Carrier) :
    g.bracket g.zero x = g.zero :=
  addMapZero (A := g.toAbGrp) (B := g.toAbGrp) (f := fun y => g.bracket y x) (fun y z => g.bracket_add_left y z x)

theorem extSkew {R : CRing} {g : LieAlg R} {M : LieMod g} (E : LieExt g M)
    (p q : M.Carrier × g.Carrier) :
    (E.bracket p q).1 = M.neg (E.bracket q p).1 :=
  alternatingSkew (prodGrp M.toAbGrp g.toAbGrp) M.toAbGrp (fun a b => (E.bracket a b).1)
    (fun a b c => congrArg Prod.fst (E.bracket_add_left a b c))
    (fun a b c => congrArg Prod.fst (E.bracket_add_right a b c))
    (fun a => congrArg Prod.fst (E.bracket_self a)) p q

theorem curvSkew {R : CRing} {g : LieAlg R} {M : LieMod g} (w : LieCocycle2 g M) (x y : g.Carrier) :
    w.toFun x y = M.neg (w.toFun y x) :=
  alternatingSkew g.toAbGrp M.toAbGrp w.toFun w.add_left w.add_right w.alt x y

theorem curvZeroLeft {R : CRing} {g : LieAlg R} {M : LieMod g} (w : LieCocycle2 g M) (x : g.Carrier) :
    w.toFun g.zero x = M.zero :=
  addMapZero (A := g.toAbGrp) (B := M.toAbGrp) (f := fun y => w.toFun y x) (fun y z => w.add_left y z x)
theorem curvZeroRight {R : CRing} {g : LieAlg R} {M : LieMod g} (w : LieCocycle2 g M) (x : g.Carrier) :
    w.toFun x g.zero = M.zero := addMapZero (w.add_right x)

theorem lieNormal {R : CRing} {g : LieAlg R} {M : LieMod g} (E : LieExt g M)
    (p q : M.Carrier × g.Carrier) :
    E.bracket p q =
      (M.add (M.sub (M.act p.2 q.1) (M.act q.2 p.1)) (lieExtToCocycleFun E p.2 q.2), g.bracket p.2 q.2) := by
  apply Prod.ext
  · have h := congrArg Prod.fst (E.bracket_add_left (M.zero, p.2) (p.1,g.zero) q)
    change (E.bracket (M.add M.zero p.1,g.add p.2 g.zero) q).1 =
      M.add (E.bracket (M.zero,p.2) q).1 (E.bracket (p.1,g.zero) q).1 at h
    rw [M.zero_add, g.add_zero] at h
    have h1 := congrArg Prod.fst (E.bracket_add_right (M.zero,p.2) (M.zero,q.2) (q.1,g.zero))
    change (E.bracket (M.zero,p.2) (M.add M.zero q.1,g.add q.2 g.zero)).1 =
      M.add (E.bracket (M.zero,p.2) (M.zero,q.2)).1 (E.bracket (M.zero,p.2) (q.1,g.zero)).1 at h1
    rw [M.zero_add, g.add_zero, E.action_compat] at h1
    have h2 := congrArg Prod.fst (E.bracket_add_right (p.1,g.zero) (M.zero,q.2) (q.1,g.zero))
    change (E.bracket (p.1,g.zero) (M.add M.zero q.1,g.add q.2 g.zero)).1 =
      M.add (E.bracket (p.1,g.zero) (M.zero,q.2)).1 (E.bracket (p.1,g.zero) (q.1,g.zero)).1 at h2
    rw [M.zero_add, g.add_zero, extSkew E (p.1,g.zero) (M.zero,q.2), E.action_compat, E.ideal_left] at h2
    change (E.bracket p q).1 =
      M.add (M.sub (M.act p.2 q.1) (M.act q.2 p.1)) (lieExtToCocycleFun E p.2 q.2)
    change (E.bracket p q).1 = _ at h
    rw [h, h1, h2]
    unfold lieExtToCocycleFun
    simp only [aa, an, az, asub]
    abel
  · exact E.proj_bracket p q

theorem lieCurvPair {R : CRing} {g : LieAlg R} {M : LieMod g} (E : LieExt g M) (x y : g.Carrier) :
    E.bracket (M.zero,x) (M.zero,y) =
      (lieExtToCocycleFun E x y, g.bracket x y) :=
  Prod.ext rfl (E.proj_bracket _ _)

def lieCurv {R : CRing} {g : LieAlg R} {M : LieMod g} (E : LieExt g M) : LieCocycle2 g M where
  toFun := lieExtToCocycleFun E
  alt x := congrArg Prod.fst (E.bracket_self (M.zero,x))
  add_left x y z := by
    have h := congrArg Prod.fst (E.bracket_add_left (M.zero,x) (M.zero,y) (M.zero,z))
    change (E.bracket (M.add M.zero M.zero,g.add x y) (M.zero,z)).1 =
      M.add (E.bracket (M.zero,x) (M.zero,z)).1 (E.bracket (M.zero,y) (M.zero,z)).1 at h
    rw [M.zero_add] at h
    exact h
  add_right x y z := by
    have h := congrArg Prod.fst (E.bracket_add_right (M.zero,x) (M.zero,y) (M.zero,z))
    change (E.bracket (M.zero,x) (M.add M.zero M.zero,g.add y z)).1 =
      M.add (E.bracket (M.zero,x) (M.zero,y)).1 (E.bracket (M.zero,x) (M.zero,z)).1 at h
    rw [M.zero_add] at h
    exact h
  smul_left r x y := by
    have h := congrArg Prod.fst (E.bracket_smul_left r (M.zero,x) (M.zero,y))
    change (E.bracket (M.smul r M.zero,g.smul r x) (M.zero,y)).1 =
      M.smul r (E.bracket (M.zero,x) (M.zero,y)).1 at h
    rw [lieSmulZero] at h
    exact h
  smul_right r x y := by
    have h := congrArg Prod.fst (E.bracket_smul_right r (M.zero,x) (M.zero,y))
    change (E.bracket (M.zero,x) (M.smul r M.zero,g.smul r y)).1 =
      M.smul r (E.bracket (M.zero,x) (M.zero,y)).1 at h
    rw [lieSmulZero] at h
    exact h
  cocycle x y z := by
    have h := congrArg Prod.fst (E.jacobi (M.zero,x) (M.zero,y) (M.zero,z))
    change M.add (E.bracket (M.zero,x) (E.bracket (M.zero,y) (M.zero,z))).1
      (M.add (E.bracket (M.zero,y) (E.bracket (M.zero,z) (M.zero,x))).1
        (E.bracket (M.zero,z) (E.bracket (M.zero,x) (M.zero,y))).1) = M.zero at h
    rw [lieCurvPair E y z, lieCurvPair E z x, lieCurvPair E x y] at h
    rw [lieNormal E (M.zero,x) _, lieNormal E (M.zero,y) _, lieNormal E (M.zero,z) _] at h
    change M.add (M.add (M.sub (M.act x (lieExtToCocycleFun E y z)) (M.act (g.bracket y z) M.zero))
        (lieExtToCocycleFun E x (g.bracket y z)))
      (M.add (M.add (M.sub (M.act y (lieExtToCocycleFun E z x)) (M.act (g.bracket z x) M.zero))
        (lieExtToCocycleFun E y (g.bracket z x)))
        (M.add (M.sub (M.act z (lieExtToCocycleFun E x y)) (M.act (g.bracket x y) M.zero))
        (lieExtToCocycleFun E z (g.bracket x y)))) = M.zero at h
    simp only [lieActZero] at h
    have hxy : ∀ a b, lieExtToCocycleFun E a b = M.neg (lieExtToCocycleFun E b a) :=
      fun a b => extSkew E (M.zero,a) (M.zero,b)
    rw [hxy x (g.bracket y z), hxy y (g.bracket z x), hxy z (g.bracket x y)] at h
    change M.add (M.sub (M.act x (lieExtToCocycleFun E y z)) (lieExtToCocycleFun E (g.bracket y z) x))
      (M.add (M.sub (M.act y (lieExtToCocycleFun E z x)) (lieExtToCocycleFun E (g.bracket z x) y))
        (M.sub (M.act z (lieExtToCocycleFun E x y)) (lieExtToCocycleFun E (g.bracket x y) z))) = M.zero
    simp only [aa, an, asub, az, sub_eq_add_neg, neg_zero, add_zero] at h ⊢
    exact h


abbrev lieFromFun {R : CRing} {g : LieAlg R} {M : LieMod g} (w : LieCocycle2 g M)
    (p q : M.Carrier × g.Carrier) : M.Carrier × g.Carrier :=
  (M.add (M.sub (M.act p.2 q.1) (M.act q.2 p.1)) (w.toFun p.2 q.2), g.bracket p.2 q.2)

def lieFromCurv {R : CRing} {g : LieAlg R} {M : LieMod g} (w : LieCocycle2 g M) : LieExt g M where
  bracket := lieFromFun w
  proj_bracket := fun _ _ => rfl
  ideal_left m n := by
    apply Prod.ext
    · change M.add (M.sub (M.act g.zero n) (M.act g.zero m)) (w.toFun g.zero g.zero) = M.zero
      rw [lieZeroAct, lieZeroAct, w.alt]
      simp only [aa, asub, az, sub_self, add_zero]
    · exact g.bracket_self _
  action_compat x m := by
    apply Prod.ext
    · change M.add (M.sub (M.act x m) (M.act g.zero M.zero)) (w.toFun x g.zero) = M.act x m
      rw [lieZeroAct, curvZeroRight]
      simp only [aa, asub, az, sub_zero, add_zero]
    · exact bracketZeroRight g x
  bracket_self p := by
    apply Prod.ext
    · change M.add (M.sub (M.act p.2 p.1) (M.act p.2 p.1)) (w.toFun p.2 p.2) = M.zero
      rw [w.alt]
      simp only [aa, asub, az, sub_self, add_zero]
    · exact g.bracket_self p.2
  bracket_add_left p q r := by
    apply Prod.ext
    · change M.add (M.sub (M.act (g.add p.2 q.2) r.1) (M.act r.2 (M.add p.1 q.1))) (w.toFun (g.add p.2 q.2) r.2) =
        M.add (M.add (M.sub (M.act p.2 r.1) (M.act r.2 p.1)) (w.toFun p.2 r.2))
          (M.add (M.sub (M.act q.2 r.1) (M.act r.2 q.1)) (w.toFun q.2 r.2))
      rw [M.act_add_left, M.act_add_right, w.add_left]
      simp only [aa, asub]
      abel
    · exact g.bracket_add_left _ _ _
  bracket_add_right p q r := by
    apply Prod.ext
    · change M.add (M.sub (M.act p.2 (M.add q.1 r.1)) (M.act (g.add q.2 r.2) p.1)) (w.toFun p.2 (g.add q.2 r.2)) =
        M.add (M.add (M.sub (M.act p.2 q.1) (M.act q.2 p.1)) (w.toFun p.2 q.2))
          (M.add (M.sub (M.act p.2 r.1) (M.act r.2 p.1)) (w.toFun p.2 r.2))
      rw [M.act_add_left, M.act_add_right, w.add_right]
      simp only [aa, asub]
      abel
    · exact g.bracket_add_right _ _ _
  bracket_smul_left c p q := by
    apply Prod.ext
    · change M.add (M.sub (M.act (g.smul c p.2) q.1) (M.act q.2 (M.smul c p.1))) (w.toFun (g.smul c p.2) q.2) =
        M.smul c (M.add (M.sub (M.act p.2 q.1) (M.act q.2 p.1)) (w.toFun p.2 q.2))
      rw [M.act_smul_left, M.act_smul_right, w.smul_left, M.smul_add, lieSmulSub]
    · exact g.bracket_smul_left _ _ _
  bracket_smul_right c p q := by
    apply Prod.ext
    · change M.add (M.sub (M.act p.2 (M.smul c q.1)) (M.act (g.smul c q.2) p.1)) (w.toFun p.2 (g.smul c q.2)) =
        M.smul c (M.add (M.sub (M.act p.2 q.1) (M.act q.2 p.1)) (w.toFun p.2 q.2))
      rw [M.act_smul_left, M.act_smul_right, w.smul_right, M.smul_add, lieSmulSub]
    · exact g.bracket_smul_right _ _ _
  jacobi p q r := by
    apply Prod.ext
    · change M.add (M.add (M.sub (M.act p.2 (M.add (M.sub (M.act q.2 r.1) (M.act r.2 q.1)) (w.toFun q.2 r.2)))
        (M.act (g.bracket q.2 r.2) p.1)) (w.toFun p.2 (g.bracket q.2 r.2)))
        (M.add (M.add (M.sub (M.act q.2 (M.add (M.sub (M.act r.2 p.1) (M.act p.2 r.1)) (w.toFun r.2 p.2)))
          (M.act (g.bracket r.2 p.2) q.1)) (w.toFun q.2 (g.bracket r.2 p.2)))
          (M.add (M.sub (M.act r.2 (M.add (M.sub (M.act p.2 q.1) (M.act q.2 p.1)) (w.toFun p.2 q.2)))
          (M.act (g.bracket p.2 q.2) r.1)) (w.toFun r.2 (g.bracket p.2 q.2)))) = M.zero
      simp only [M.act_add_right, lieActSub, M.act_bracket]
      rw [curvSkew w p.2 (g.bracket q.2 r.2), curvSkew w q.2 (g.bracket r.2 p.2),
        curvSkew w r.2 (g.bracket p.2 q.2)]
      have h := w.cocycle p.2 q.2 r.2
      simp only [aa, asub, an, az] at *
      calc
        _ = (M.act p.2 (w.toFun q.2 r.2) - w.toFun (g.bracket q.2 r.2) p.2) +
          ((M.act q.2 (w.toFun r.2 p.2) - w.toFun (g.bracket r.2 p.2) q.2) +
          (M.act r.2 (w.toFun p.2 q.2) - w.toFun (g.bracket p.2 q.2) r.2)) := by abel
        _ = _ := h
    · exact g.jacobi p.2 q.2 r.2

theorem lieCocycleExt {R : CRing} {g : LieAlg R} {M : LieMod g} {w v : LieCocycle2 g M}
    (h : ∀ x y, w.toFun x y = v.toFun x y) : w = v := by
  cases w; cases v; congr; exact funext (fun x => funext (h x))

theorem lieExtensionExt {R : CRing} {g : LieAlg R} {M : LieMod g} {E F : LieExt g M}
    (h : ∀ x y, E.bracket x y = F.bracket x y) : E = F := by
  cases E; cases F; congr; exact funext (fun x => funext (h x))

theorem lieCurvBij {R : CRing} (g : LieAlg R) (M : LieMod g) : Function.Bijective (@lieCurv R g M) := by
  constructor
  · intro E F h
    apply lieExtensionExt
    intro p q
    rw [lieNormal E, lieNormal F]
    have hh := congrArg (fun w : LieCocycle2 g M => w.toFun p.2 q.2) h
    exact congrArg (fun m => (M.add (M.sub (M.act p.2 q.1) (M.act q.2 p.1)) m, g.bracket p.2 q.2)) hh
  · intro w
    refine ⟨lieFromCurv w, lieCocycleExt ?_⟩
    intro x y
    change M.add (M.sub (M.act x M.zero) (M.act y M.zero)) (w.toFun x y) = w.toFun x y
    rw [lieActZero, lieActZero]
    simp only [aa, asub, az, sub_self, zero_add]

theorem lieRel {R : CRing} {g : LieAlg R} {M : LieMod g} (E F : LieExt g M) :
    LieExtEquiv E F ↔ LieCohom2 (lieCurv E) (lieCurv F) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, fun x y => ?_⟩
    have h := ha (M.zero,x) (M.zero,y)
    change (M.add (E.bracket (M.zero,x) (M.zero,y)).1 (a.toFun (E.bracket (M.zero,x) (M.zero,y)).2),
      (E.bracket (M.zero,x) (M.zero,y)).2) = F.bracket (M.add M.zero (a.toFun x),x) (M.add M.zero (a.toFun y),y) at h
    rw [lieCurvPair E, M.zero_add, M.zero_add, lieNormal F] at h
    have hh := congrArg Prod.fst h
    change M.add (lieExtToCocycleFun E x y) (a.toFun (g.bracket x y)) =
      M.add (M.sub (M.act x (a.toFun y)) (M.act y (a.toFun x))) (lieExtToCocycleFun F x y) at hh
    change M.sub (lieExtToCocycleFun E x y) (lieExtToCocycleFun F x y) =
      M.sub (M.sub (M.act x (a.toFun y)) (M.act y (a.toFun x))) (a.toFun (g.bracket x y))
    simp only [aa, asub] at hh ⊢
    calc
      _ = (lieExtToCocycleFun E x y + a.toFun (g.bracket x y)) -
          (lieExtToCocycleFun F x y + a.toFun (g.bracket x y)) := by abel
      _ = _ := by rw [hh]; abel
  · rintro ⟨a, ha⟩
    refine ⟨a, fun p q => ?_⟩
    have h := ha p.2 q.2
    change M.sub (lieExtToCocycleFun E p.2 q.2) (lieExtToCocycleFun F p.2 q.2) =
      M.sub (M.sub (M.act p.2 (a.toFun q.2)) (M.act q.2 (a.toFun p.2))) (a.toFun (g.bracket p.2 q.2)) at h
    change (M.add (E.bracket p q).1 (a.toFun (E.bracket p q).2), (E.bracket p q).2) =
      F.bracket (M.add p.1 (a.toFun p.2), p.2) (M.add q.1 (a.toFun q.2), q.2)
    rw [lieNormal E, lieNormal F]
    apply Prod.ext
    · change M.add (M.add (M.sub (M.act p.2 q.1) (M.act q.2 p.1)) (lieExtToCocycleFun E p.2 q.2))
        (a.toFun (g.bracket p.2 q.2)) =
      M.add (M.sub (M.act p.2 (M.add q.1 (a.toFun q.2))) (M.act q.2 (M.add p.1 (a.toFun p.2)))) (lieExtToCocycleFun F p.2 q.2)
      rw [M.act_add_right, M.act_add_right]
      simp only [aa, asub] at h ⊢
      calc
        _ = (M.act p.2 q.1 - M.act q.2 p.1 + lieExtToCocycleFun F p.2 q.2 + a.toFun (g.bracket p.2 q.2)) +
            (lieExtToCocycleFun E p.2 q.2 - lieExtToCocycleFun F p.2 q.2) := by abel
        _ = _ := by rw [h]; abel
    · rfl

def lieClassMap {R : CRing} {g : LieAlg R} {M : LieMod g} : LieExtClass g M → LieH2 g M :=
  Quot.lift (fun E => Quot.mk _ (lieCurv E)) (fun E F h => Quot.sound ((lieRel E F).mp h))

theorem lieClassBij {R : CRing} (g : LieAlg R) (M : LieMod g) : Function.Bijective (@lieClassMap R g M) :=
  quotientBij _ (lieCurvBij g M) lieRel _ (fun _ => rfl)


def lieWitnessEval : LieH2 abelianZ2Lie trivialZLieMod → Int :=
  Quot.lift (fun w => w.toFun (1,0) (0,1)) (by
    intro w v h
    obtain ⟨a, ha⟩ := h
    have hz : a.toFun (0,0) = 0 := addMapZero a.map_add
    have he := ha (1,0) (0,1)
    change w.toFun (1,0) (0,1) + -(v.toFun (1,0) (0,1)) =
      0 + -0 + -(a.toFun (0,0)) at he
    rw [hz] at he
    change w.toFun (1,0) (0,1) = v.toFun (1,0) (0,1)
    change (w.toFun (1,0) (0,1) : Int) + -(v.toFun (1,0) (0,1)) = (0 : Int) at he
    have hh := eq_neg_of_add_eq_zero_left he
    simpa only [neg_neg] using hh)

theorem lieWitness :
    Quot.mk (@LieCohom2 intCRing abelianZ2Lie trivialZLieMod) heisenbergCocycle ≠
      Quot.mk (@LieCohom2 intCRing abelianZ2Lie trivialZLieMod) zeroLieCocycle := by
  intro h
  have he := congrArg lieWitnessEval h
  change (1 : Int) = 0 at he
  omega

def grpWitnessEval : GrpH2 z2Grp trivialZ2Mod → Bool :=
  Quot.lift (fun w => w.toFun true true) (by
    intro w v h
    obtain ⟨a, ha⟩ := h
    have hz : a.toFun false = false := a.map_one
    have he := ha true true
    change xor (w.toFun true true) (v.toFun true true) = xor (xor (a.toFun true) (a.toFun true)) (a.toFun false) at he
    rw [hz] at he
    cases hw : w.toFun true true <;> cases hv : v.toFun true true <;> cases ha' : a.toFun true <;>
      simp_all)

theorem grpWitness :
    Quot.mk (@GrpCohom2 z2Grp trivialZ2Mod) z4GrpCocycle ≠
      Quot.mk (@GrpCohom2 z2Grp trivialZ2Mod) zeroGrpCocycle := by
  intro h
  have he := congrArg grpWitnessEval h
  change true = false at he
  contradiction

theorem idealWitness : ¬ ImageIsIdeal z1ToAff1 := by
  intro h
  obtain ⟨z, hz⟩ := h 1 (0,1)
  have he := congrArg Prod.snd hz
  change (0 : Int) = 1 at he
  omega

end OMA.Aux_mo_262658

open OMA.S_mo_262658 OMA.Aux_mo_262658 in
theorem OMA.solution : type_of% @OMA.S_mo_262658.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, lieWitness, grpWitness, idealWitness⟩
  · intro R g U M
    refine ⟨Equiv.ofBijective _ (lieBij g U M), fun _ => rfl, ?_⟩
    intro psi
    exact lieInner g U M psi
  · intro R G RG M
    refine ⟨Equiv.ofBijective _ (grpBij G RG M), fun _ => rfl, ?_⟩
    intro psi
    exact grpInner G RG M psi
  · intro R A P M
    exact ⟨⟨Equiv.ofBijective _ (homAugBij A P M), fun _ => rfl⟩,
      fun n => ⟨Equiv.ofBijective _ (shiftBij A P M n), fun _ => rfl⟩⟩
  · intro R g M
    exact ⟨Equiv.ofBijective _ (lieClassBij g M), fun E => ⟨lieCurv E, rfl, rfl⟩⟩
  · intro G M
    exact ⟨Equiv.ofBijective _ (grpClassBij G M), fun E => ⟨grpCurv E, rfl, rfl⟩⟩
