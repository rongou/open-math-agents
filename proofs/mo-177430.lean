import OMAStatements.S_mo_177430
import Mathlib

-- Problem: mo-177430
-- Upstream: https://mathoverflow.net/questions/177430
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_177430
open OMA.S_mo_177430
universe u
variable {R : S_mo_177430.CommRing.{u}}

-- Elementary additive identities for the supplied module structure.
abbrev ag (M : RModule R) : AddCommGroup M.carrier where
  add := M.add
  zero := M.zero
  neg := M.neg
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero a := (M.add_comm _ _).trans (M.zero_add _)
  neg_add_cancel := M.neg_add_cancel
  add_comm := M.add_comm
  nsmul := @nsmulRec _ ⟨M.zero⟩ ⟨M.add⟩
  zsmul := @zsmulRec _ ⟨M.zero⟩ ⟨M.add⟩ ⟨M.neg⟩ (@nsmulRec _ ⟨M.zero⟩ ⟨M.add⟩)

variable {A B D : RModule R}

theorem az (a : A.carrier) : A.add a A.zero = a := by
  let := ag A
  exact add_zero a

theorem nz : A.neg A.zero = A.zero := by
  let := ag A
  exact neg_zero

theorem ann (a : A.carrier) : A.add a (A.neg a) = A.zero := by
  let := ag A
  exact add_neg_cancel a

theorem negneg (a : A.carrier) : A.neg (A.neg a) = a := by
  let := ag A
  exact neg_neg a

theorem na (a b : A.carrier) : A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  let := ag A
  exact neg_add a b

theorem diffzero (a b : A.carrier) : A.add a (A.neg b) = A.zero ↔ a = b := by
  let := ag A
  exact add_neg_eq_zero

theorem diffadd (a b : A.carrier) : A.add (A.add a (A.neg b)) b = a := by
  let := ag A
  change (a + -b) + b = a
  abel

theorem diffassoc (a b c : A.carrier) : A.add (A.add a (A.neg b)) (A.add b (A.neg c)) = A.add a (A.neg c) := by
  let := ag A
  change (a + -b) + (b + -c) = a + -c
  abel

theorem diffneg (a b : A.carrier) : A.neg (A.add a (A.neg b)) = A.add b (A.neg a) := by
  let := ag A
  change -(a + -b) = b + -a
  abel

theorem lz (f : LinMap A B) : f.toFun A.zero = B.zero := by
  let := ag B
  have h := f.map_add A.zero A.zero
  rw [A.zero_add] at h
  exact (add_left_cancel (show f.toFun A.zero + 0 = f.toFun A.zero + f.toFun A.zero from (add_zero _).trans h)).symm

theorem ln (f : LinMap A B) (a : A.carrier) : f.toFun (A.neg a) = B.neg (f.toFun a) := by
  let := ag B
  have h := f.map_add (A.neg a) a
  rw [A.neg_add_cancel, lz] at h
  exact add_right_cancel (show f.toFun (A.neg a) + f.toFun a = -f.toFun a + f.toFun a from h.symm.trans (neg_add_cancel _).symm)

theorem ld (f : LinMap A B) (a b : A.carrier) :
    f.toFun (A.add a (A.neg b)) = B.add (f.toFun a) (B.neg (f.toFun b)) := by
  rw [f.map_add, ln]

theorem sz (r : R.carrier) : A.smul r A.zero = A.zero := by
  let f : LinMap A A := ⟨A.smul r, A.smul_add r, fun s x => by rw [← A.mul_smul, R.mul_comm, A.mul_smul]⟩
  exact lz f

theorem zs (a : A.carrier) : A.smul R.zero a = A.zero := by
  let := ag A
  have h := A.add_smul R.zero R.zero a
  rw [R.zero_add] at h
  exact (add_left_cancel (show A.smul R.zero a + 0 = A.smul R.zero a + A.smul R.zero a from (add_zero _).trans h)).symm

theorem qeq (S : S_mo_177430.Submodule A) (a b : A.carrier) : quotMk A S a = quotMk A S b ↔ S.mem (A.add a (A.neg b)) := by
  constructor
  · intro h
    have hh : Relation.EqvGen (QuotRel A S) a b := Quot.eq.mp h
    clear h
    induction hh with
    | rel _ _ h => exact h
    | refl a => rw [ann]; exact S.zero_mem
    | symm a b _ ih => rw [← diffneg]; exact S.neg_mem ih
    | trans a b c _ _ ih1 ih2 => rw [← diffassoc a b c]; exact S.add_mem ih1 ih2
  · intro h; exact Quot.sound (r := QuotRel A S) h

theorem qzero (S : S_mo_177430.Submodule A) (a : A.carrier) : quotMk A S a = (quotMod A S).zero ↔ S.mem a := by
  change quotMk A S a = quotMk A S A.zero ↔ _
  rw [qeq, nz, az]

end OMA.Aux_mo_177430

namespace OMA.Aux_mo_177430
open OMA.S_mo_177430
universe u
variable {R : S_mo_177430.CommRing.{u}} {C' C C'' : CochainComplex R}
variable {i : CochainMap C' C} {p : CochainMap C C''}

theorem ipzero (h : IsShortExact i p) (n : Nat) (x : (C'.obj n).carrier) :
    (p.f n).toFun ((i.f n).toFun x) = (C''.obj n).zero :=
  (h.exact n _).2 ⟨x, rfl⟩

theorem hzero {K : CochainComplex R} {n : Nat} (z : Cocycle K n) :
    cohomologyClass K n z = (cohomologyMod K n).zero ↔ IsCoboundary K n z :=
  qzero (coboundarySub K n) z

theorem heq {K : CochainComplex R} {n : Nat} (a b : Cocycle K n) :
    cohomologyClass K n a = cohomologyClass K n b ↔
    IsCoboundary K n ((cocycleMod K n).add a ((cocycleMod K n).neg b)) :=
  qeq (coboundarySub K n) a b

def cycleMap {K L : CochainComplex R} (f : CochainMap K L) (n : Nat) (z : Cocycle K n) : Cocycle L n :=
  ⟨(f.f n).toFun z.1, by rw [f.comm, z.2, lz]⟩

theorem hm {K L : CochainComplex R} (f : CochainMap K L) (n : Nat) (z : Cocycle K n) :
    (cohomologyMap f n).toFun (cohomologyClass K n z) = cohomologyClass L n (cycleMap f n z) := rfl

theorem mk_add {K : CochainComplex R} {n : Nat} (a b : Cocycle K n) :
    cohomologyClass K n ((cocycleMod K n).add a b) =
      (cohomologyMod K n).add (cohomologyClass K n a) (cohomologyClass K n b) := rfl

theorem mk_smul {K : CochainComplex R} {n : Nat} (r : R.carrier) (a : Cocycle K n) :
    cohomologyClass K n ((cocycleMod K n).smul r a) =
      (cohomologyMod K n).smul r (cohomologyClass K n a) := rfl

noncomputable def liftC (h : IsShortExact i p) (n : Nat) (z : (C''.obj n).carrier) : (C.obj n).carrier :=
  (h.v_surj n z).choose

theorem liftC_spec (h : IsShortExact i p) (n : Nat) (z : (C''.obj n).carrier) :
    (p.f n).toFun (liftC h n z) = z := (h.v_surj n z).choose_spec

theorem liftDiff_exists (h : IsShortExact i p) (n : Nat) (z : Cocycle C'' n) :
    ∃ a : (C'.obj (n+1)).carrier, (i.f (n+1)).toFun a = (C.d n).toFun (liftC h n z.1) := by
  apply (h.exact (n+1) _).mp
  rw [← p.comm, liftC_spec, z.2]

noncomputable def deltaCycle (h : IsShortExact i p) (n : Nat) (z : Cocycle C'' n) : Cocycle C' (n+1) :=
  ⟨(liftDiff_exists h n z).choose, by
    apply h.u_inj (n+2)
    rw [← i.comm, (liftDiff_exists h n z).choose_spec, C.d_comp_d, lz]⟩

theorem deltaCycle_spec (h : IsShortExact i p) (n : Nat) (z : Cocycle C'' n) :
    (i.f (n+1)).toFun (deltaCycle h n z).1 = (C.d n).toFun (liftC h n z.1) :=
  (liftDiff_exists h n z).choose_spec

theorem delta_indep (h : IsShortExact i p) (n : Nat) (z w : Cocycle C'' n)
    (c e : (C.obj n).carrier) (a b : Cocycle C' (n+1))
    (hc : (p.f n).toFun c = z.1) (he : (p.f n).toFun e = w.1)
    (ha : (i.f (n+1)).toFun a.1 = (C.d n).toFun c)
    (hb : (i.f (n+1)).toFun b.1 = (C.d n).toFun e)
    (hw : IsCoboundary C'' n ((cocycleMod C'' n).add z ((cocycleMod C'' n).neg w))) :
    cohomologyClass C' (n+1) a = cohomologyClass C' (n+1) b := by
  apply (heq a b).2
  change ∃ x : (C'.obj n).carrier, (C'.d n).toFun x = (C'.obj (n+1)).add a.1 ((C'.obj (n+1)).neg b.1)
  have hd : (p.f n).toFun ((C.obj n).add c ((C.obj n).neg e)) =
      (C''.obj n).add z.1 ((C''.obj n).neg w.1) := by rw [ld, hc, he]
  have ht : ∃ t : (C.obj n).carrier, (p.f n).toFun t = (C''.obj n).add z.1 ((C''.obj n).neg w.1) ∧
      (C.d n).toFun t = (C.obj (n+1)).zero := by
    cases n with
    | zero =>
      refine ⟨(C.obj 0).zero, ?_, lz _⟩
      exact (lz _).trans hw.symm
    | succ k =>
      obtain ⟨t, ht⟩ := hw
      obtain ⟨s, hs⟩ := h.v_surj k t
      refine ⟨(C.d k).toFun s, ?_, C.d_comp_d k s⟩
      rw [← p.comm, hs]
      exact ht
  obtain ⟨t, ht, ht'⟩ := ht
  obtain ⟨x, hx⟩ := (h.exact n ((C.obj n).add ((C.obj n).add c ((C.obj n).neg e)) ((C.obj n).neg t))).1 (by rw [ld, hd, ht, ann])
  refine ⟨x, h.u_inj (n+1) _ _ ?_⟩
  rw [← i.comm, hx, ld, ld, ht', nz, az, ld, ha, hb]

theorem delta_any (h : IsShortExact i p) (n : Nat) (z : Cocycle C'' n)
    (c : (C.obj n).carrier) (a : Cocycle C' (n+1))
    (hc : (p.f n).toFun c = z.1)
    (ha : (i.f (n+1)).toFun a.1 = (C.d n).toFun c) :
    cohomologyClass C' (n+1) (deltaCycle h n z) = cohomologyClass C' (n+1) a :=
  delta_indep h n z z (liftC h n z.1) c (deltaCycle h n z) a
    (liftC_spec h n z.1) hc (deltaCycle_spec h n z) ha ((heq z z).1 rfl)

noncomputable def delta (h : IsShortExact i p) (n : Nat) : LinMap (cohomologyMod C'' n) (cohomologyMod C' (n+1)) where
  toFun := Quot.lift (fun z => cohomologyClass C' (n+1) (deltaCycle h n z))
    (fun z w hw => delta_indep h n z w _ _ _ _ (liftC_spec h n z.1) (liftC_spec h n w.1)
      (deltaCycle_spec h n z) (deltaCycle_spec h n w) hw)
  map_add := by
    intro a b
    induction a using Quot.ind with | _ z =>
    induction b using Quot.ind with | _ w =>
    change Cocycle C'' n at z w
    change cohomologyClass C' (n+1) (deltaCycle h n ((cocycleMod C'' n).add z w)) =
      cohomologyClass C' (n+1) ((cocycleMod C' (n+1)).add (deltaCycle h n z) (deltaCycle h n w))
    apply delta_any h n _ ((C.obj n).add (liftC h n z.1) (liftC h n w.1))
    · rw [(p.f n).map_add, liftC_spec, liftC_spec]; rfl
    · change (i.f (n+1)).toFun ((C'.obj (n+1)).add (deltaCycle h n z).1 (deltaCycle h n w).1) = _
      rw [(i.f (n+1)).map_add, deltaCycle_spec, deltaCycle_spec, (C.d n).map_add]
  map_smul := by
    intro r a
    induction a using Quot.ind with | _ z =>
    change Cocycle C'' n at z
    change cohomologyClass C' (n+1) (deltaCycle h n ((cocycleMod C'' n).smul r z)) =
      cohomologyClass C' (n+1) ((cocycleMod C' (n+1)).smul r (deltaCycle h n z))
    apply delta_any h n _ ((C.obj n).smul r (liftC h n z.1))
    · rw [(p.f n).map_smul, liftC_spec]; rfl
    · change (i.f (n+1)).toFun ((C'.obj (n+1)).smul r (deltaCycle h n z).1) = _
      rw [(i.f (n+1)).map_smul, deltaCycle_spec, (C.d n).map_smul]

theorem delta_spec (h : IsShortExact i p) (n : Nat) : IsConnectingHom i p n (delta h n) :=
  delta_any h n

end OMA.Aux_mo_177430

namespace OMA.Aux_mo_177430
open OMA.S_mo_177430
universe u
variable {R : S_mo_177430.CommRing.{u}} {C' C C'' : CochainComplex R}
variable {i : CochainMap C' C} {p : CochainMap C C''}

theorem initial (h : IsShortExact i p) (a b : (cohomologyMod C' 0).carrier)
    (hab : (cohomologyMap i 0).toFun a = (cohomologyMap i 0).toFun b) : a = b := by
  induction a using Quot.ind with | _ a =>
  induction b using Quot.ind with | _ b =>
  change Cocycle C' 0 at a b
  change (cohomologyMap i 0).toFun (cohomologyClass C' 0 a) = (cohomologyMap i 0).toFun (cohomologyClass C' 0 b) at hab
  rw [hm, hm, heq] at hab
  change (C.obj 0).add ((i.f 0).toFun a.1) ((C.obj 0).neg ((i.f 0).toFun b.1)) = (C.obj 0).zero at hab
  have hh := h.u_inj 0 _ _ ((diffzero _ _).1 hab)
  exact congrArg (cohomologyClass C' 0) (Subtype.ext hh)

theorem comp_ip (h : IsShortExact i p) (n : Nat) (x : (cohomologyMod C' n).carrier) :
    (cohomologyMap p n).toFun ((cohomologyMap i n).toFun x) = (cohomologyMod C'' n).zero := by
  induction x using Quot.ind with | _ a =>
  change Cocycle C' n at a
  change (cohomologyMap p n).toFun ((cohomologyMap i n).toFun (cohomologyClass C' n a)) = _
  rw [hm, hm]
  have hh : cycleMap p n (cycleMap i n a) = (cocycleMod C'' n).zero := Subtype.ext (ipzero h n a.1)
  rw [hh]; rfl

theorem comp_pd (h : IsShortExact i p) (n : Nat) (x : (cohomologyMod C n).carrier) :
    (delta h n).toFun ((cohomologyMap p n).toFun x) = (cohomologyMod C' (n+1)).zero := by
  induction x using Quot.ind with | _ a =>
  change Cocycle C n at a
  change (delta h n).toFun ((cohomologyMap p n).toFun (cohomologyClass C n a)) = _
  rw [hm]
  exact delta_spec h n (cycleMap p n a) a.1 (cocycleMod C' (n+1)).zero rfl (by rw [a.2]; exact lz _)

theorem comp_di (h : IsShortExact i p) (n : Nat) (x : (cohomologyMod C'' n).carrier) :
    (cohomologyMap i (n+1)).toFun ((delta h n).toFun x) = (cohomologyMod C (n+1)).zero := by
  induction x using Quot.ind with | _ a =>
  change Cocycle C'' n at a
  change (cohomologyMap i (n+1)).toFun (cohomologyClass C' (n+1) (deltaCycle h n a)) = _
  rw [hm, hzero]
  exact ⟨liftC h n a.1, (deltaCycle_spec h n a).symm⟩

theorem exact_ip (h : IsShortExact i p) (n : Nat) (x : (cohomologyMod C n).carrier) :
    (cohomologyMap p n).toFun x = (cohomologyMod C'' n).zero ↔
    ∃ y, (cohomologyMap i n).toFun y = x := by
  constructor
  · induction x using Quot.ind with | _ a =>
    change Cocycle C n at a
    change (cohomologyMap p n).toFun (cohomologyClass C n a) = _ → _
    rw [hm, hzero]
    intro ha
    have ht : ∃ t : Cocycle C n, (p.f n).toFun t.1 = (p.f n).toFun a.1 ∧ IsCoboundary C n t := by
      cases n with
      | zero =>
        refine ⟨(cocycleMod C 0).zero, ?_, rfl⟩
        exact (lz _).trans ha.symm
      | succ k =>
        obtain ⟨b, hb⟩ := ha
        obtain ⟨c, hc⟩ := h.v_surj k b
        exact ⟨⟨(C.d k).toFun c, C.d_comp_d k c⟩, by rw [← p.comm, hc]; exact hb, ⟨c, rfl⟩⟩
    obtain ⟨t, ht, ht'⟩ := ht
    obtain ⟨b, hb⟩ := (h.exact n ((C.obj n).add a.1 ((C.obj n).neg t.1))).1 (by rw [ld, ht, ann])
    have bz : (C'.d n).toFun b = (C'.obj (n+1)).zero := by
      apply h.u_inj (n+1)
      rw [← i.comm, hb, ld, a.2, t.2, nz, (C.obj (n+1)).zero_add, lz]
    refine ⟨cohomologyClass C' n ⟨b,bz⟩, ?_⟩
    change (cohomologyMap i n).toFun (cohomologyClass C' n ⟨b,bz⟩) = cohomologyClass C n a
    erw [hm]
    have hh : cycleMap i n ⟨b,bz⟩ = (cocycleMod C n).add a ((cocycleMod C n).neg t) := Subtype.ext hb
    erw [hh, mk_add]
    have hz : cohomologyClass C n ((cocycleMod C n).neg t) = (cohomologyMod C n).zero :=
      (hzero _).2 ((coboundarySub C n).neg_mem ht')
    rw [hz, az]
  · rintro ⟨y, rfl⟩
    exact comp_ip h n y

theorem exact_pd (h : IsShortExact i p) (n : Nat) (x : (cohomologyMod C'' n).carrier) :
    (delta h n).toFun x = (cohomologyMod C' (n+1)).zero ↔
    ∃ y, (cohomologyMap p n).toFun y = x := by
  constructor
  · induction x using Quot.ind with | _ a =>
    change Cocycle C'' n at a
    change cohomologyClass C' (n+1) (deltaCycle h n a) = _ → _
    rw [hzero]
    rintro ⟨b, hb⟩
    have hc : (C.d n).toFun ((C.obj n).add (liftC h n a.1) ((C.obj n).neg ((i.f n).toFun b))) = (C.obj (n+1)).zero := by
      rw [ld, i.comm, hb, deltaCycle_spec, ann]
    refine ⟨cohomologyClass C n ⟨_, hc⟩, ?_⟩
    change (cohomologyMap p n).toFun (cohomologyClass C n ⟨_,hc⟩) = cohomologyClass C'' n a
    erw [hm]
    apply congrArg (cohomologyClass C'' n)
    apply Subtype.ext
    change (p.f n).toFun ((C.obj n).add (liftC h n a.1) ((C.obj n).neg ((i.f n).toFun b))) = a.1
    rw [ld, liftC_spec, ipzero h, nz, az]
  · rintro ⟨y, rfl⟩
    exact comp_pd h n y

theorem exact_di (h : IsShortExact i p) (n : Nat) (x : (cohomologyMod C' (n+1)).carrier) :
    (cohomologyMap i (n+1)).toFun x = (cohomologyMod C (n+1)).zero ↔
    ∃ y, (delta h n).toFun y = x := by
  constructor
  · induction x using Quot.ind with | _ a =>
    change Cocycle C' (n+1) at a
    change (cohomologyMap i (n+1)).toFun (cohomologyClass C' (n+1) a) = _ → _
    rw [hm, hzero]
    rintro ⟨b, hb⟩
    change (C.d n).toFun b = (i.f (n+1)).toFun a.1 at hb
    have hz : (C''.d n).toFun ((p.f n).toFun b) = (C''.obj (n+1)).zero := by
      rw [p.comm, hb, ipzero h]
    refine ⟨cohomologyClass C'' n ⟨_, hz⟩, ?_⟩
    exact delta_spec h n ⟨_, hz⟩ b a rfl hb.symm
  · rintro ⟨y, rfl⟩
    exact comp_di h n y

theorem long_comp (h : IsShortExact i p) (n m : Nat) (x : (longSeqObjAux C' C C'' n m).carrier) :
    (longSeqDiffAux i p (delta h) n (m+1)).toFun ((longSeqDiffAux i p (delta h) n m).toFun x) =
    (longSeqObjAux C' C C'' n (m+2)).zero := by
  match m with
  | 0 => exact comp_ip h n x
  | 1 => exact comp_pd h n x
  | 2 => exact comp_di h n x
  | m+3 => exact long_comp h (n+1) m x

noncomputable def longC (h : IsShortExact i p) : CochainComplex R :=
  ⟨longSeqObjAux C' C C'' 0, longSeqDiffAux i p (delta h) 0, long_comp h 0⟩

theorem long_exact_aux (h : IsShortExact i p) (n m : Nat) (y : (longSeqObjAux C' C C'' n (m+1)).carrier) :
    (longSeqDiffAux i p (delta h) n (m+1)).toFun y = (longSeqObjAux C' C C'' n (m+2)).zero ↔
    ∃ x, (longSeqDiffAux i p (delta h) n m).toFun x = y := by
  match m with
  | 0 => exact exact_ip h n y
  | 1 => exact exact_pd h n y
  | 2 => exact exact_di h n y
  | m+3 => exact long_exact_aux h (n+1) m y

theorem long_exact (h : IsShortExact i p) : IsExactComplex (longC h) :=
  ⟨initial h, long_exact_aux h 0⟩

end OMA.Aux_mo_177430

namespace OMA.Aux_mo_177430
open OMA.S_mo_177430
universe u
variable {R : S_mo_177430.CommRing.{u}} {A B D : RModule R}

theorem tmzero (b : B.carrier) : tmul (M := A) A.zero b = (tensorMod A B).zero :=
  Quot.sound (TensorRel.zero_left b)

theorem taddl (a a' : A.carrier) (b : B.carrier) :
    tmul (A.add a a') b = (tensorMod A B).add (tmul a b) (tmul a' b) :=
  Quot.sound (TensorRel.add_left a a' b)

theorem taddr (a : A.carrier) (b b' : B.carrier) :
    tmul a (B.add b b') = (tensorMod A B).add (tmul a b) (tmul a b') :=
  Quot.sound (TensorRel.add_right a b b')

theorem tbal (r : R.carrier) (a : A.carrier) (b : B.carrier) :
    tmul (A.smul r a) b = tmul a (B.smul r b) :=
  Quot.sound (TensorRel.smul_mid r a b)

theorem tneg (a : A.carrier) (b : B.carrier) :
    tmul (A.neg a) b = (tensorMod A B).neg (tmul a b) := rfl

theorem tsm (r : R.carrier) (a : A.carrier) (b : B.carrier) :
    tmul (A.smul r a) b = (tensorMod A B).smul r (tmul a b) := rfl

theorem tmap (f : LinMap A D) (a : A.carrier) (b : B.carrier) :
    (tensorMapLeft f B).toFun (tmul a b) = tmul (f.toFun a) b := rfl

theorem t_ext (f g : LinMap (tensorMod A B) D)
    (h : ∀ a b, f.toFun (tmul a b) = g.toFun (tmul a b)) (x : (tensorMod A B).carrier) :
    f.toFun x = g.toFun x := by
  induction x using Quot.ind with | _ l =>
  induction l with
  | nil => exact (lz f).trans (lz g).symm
  | cons p t ih =>
    change f.toFun ((tensorMod A B).add (tmul p.1 p.2) (Quot.mk (TensorRel A B) t)) =
      g.toFun ((tensorMod A B).add (tmul p.1 p.2) (Quot.mk (TensorRel A B) t))
    erw [f.map_add, g.map_add, h]
    exact congrArg (D.add _) ih

def comp (g : LinMap B D) (f : LinMap A B) : LinMap A D :=
  ⟨fun a => g.toFun (f.toFun a), fun a b => by rw [f.map_add, g.map_add],
    fun r a => by rw [f.map_smul, g.map_smul]⟩

def tsum (F : A.carrier → B.carrier → D.carrier) : List (A.carrier × B.carrier) → D.carrier
  | [] => D.zero
  | p :: t => D.add (F p.1 p.2) (tsum F t)

theorem tsum_append (F : A.carrier → B.carrier → D.carrier) (l t : List (A.carrier × B.carrier)) :
    tsum F (l ++ t) = D.add (tsum F l) (tsum F t) := by
  induction l with
  | nil => exact (D.zero_add _).symm
  | cons p l ih => simp only [List.cons_append, tsum, ih, D.add_assoc]

def tlift (F : A.carrier → B.carrier → D.carrier)
    (h0 : ∀ b, F A.zero b = D.zero)
    (hl : ∀ a a' b, F (A.add a a') b = D.add (F a b) (F a' b))
    (hr : ∀ a b b', F a (B.add b b') = D.add (F a b) (F a b'))
    (hb : ∀ r a b, F (A.smul r a) b = F a (B.smul r b))
    (hs : ∀ r a b, F (A.smul r a) b = D.smul r (F a b)) : LinMap (tensorMod A B) D where
  toFun := Quot.lift (tsum F) (by
    intro l t h
    induction h with
    | add_comm l t => rw [tsum_append, tsum_append, D.add_comm]
    | zero_left b => simp only [tsum, h0, D.zero_add]
    | add_left a a' b => simp only [tsum, az, hl]
    | add_right a b b' => simp only [tsum, az, hr]
    | smul_mid r a b => simp only [tsum, hb]
    | append_left l h ih => simp only [tsum_append, ih]
    | append_right l h ih => simp only [tsum_append, ih])
  map_add := by
    intro a b
    induction a using Quot.ind with | _ l =>
    induction b using Quot.ind with | _ t =>
    exact tsum_append F l t
  map_smul := by
    intro r a
    induction a using Quot.ind with | _ l =>
    change tsum F (l.map (fun p => (A.smul r p.1, p.2))) = D.smul r (tsum F l)
    induction l with
    | nil => exact (sz r).symm
    | cons p t ih => simp only [List.map, tsum, hs, ih, D.smul_add]

theorem tlift_tmul (F : A.carrier → B.carrier → D.carrier)
    (h0 hl hr hb hs) (a : A.carrier) (b : B.carrier) :
    (tlift F h0 hl hr hb hs).toFun (tmul a b) = F a b := az _

variable {K L : CochainComplex R} (M : RModule R) (n : Nat)

def bpair (a : (cohomologyMod K n).carrier) (b : M.carrier) : (cohomologyMod (tensorComplex K M) n).carrier :=
  Quot.lift (fun z : Cocycle K n => cohomologyClass (tensorComplex K M) n (cocycleTensor K M n z b))
    (fun z w h => by
      apply (heq _ _).2
      have hh : ((cocycleMod (tensorComplex K M) n).add (cocycleTensor K M n z b)
          ((cocycleMod (tensorComplex K M) n).neg (cocycleTensor K M n w b))).1 =
          tmul ((K.obj n).add z.1 ((K.obj n).neg w.1)) b := (taddl z.1 ((K.obj n).neg w.1) b).symm
      cases n with
      | zero =>
        change (K.obj 0).add z.1 ((K.obj 0).neg w.1) = (K.obj 0).zero at h
        change _ = (tensorMod (K.obj 0) M).zero
        rw [hh, h, tmzero]
      | succ k =>
        obtain ⟨v,hv⟩ := h
        change (K.d k).toFun v = (K.obj (k+1)).add z.1 ((K.obj (k+1)).neg w.1) at hv
        refine ⟨tmul v b, ?_⟩
        change tmul ((K.d k).toFun v) b = _
        rw [hh, hv]) a

theorem bpair_mk (z : Cocycle K n) (b : M.carrier) :
    bpair M n (cohomologyClass K n z) b = cohomologyClass (tensorComplex K M) n (cocycleTensor K M n z b) := rfl

theorem bpair_zero (b : M.carrier) :
    bpair (K := K) M n (cohomologyMod K n).zero b = (cohomologyMod (tensorComplex K M) n).zero := by
  change cohomologyClass (tensorComplex K M) n (cocycleTensor K M n (cocycleMod K n).zero b) = _
  apply congrArg (cohomologyClass (tensorComplex K M) n)
  apply Subtype.ext
  exact tmzero b

theorem bpair_addl (a a' : (cohomologyMod K n).carrier) (b : M.carrier) :
    bpair M n ((cohomologyMod K n).add a a') b =
      (cohomologyMod (tensorComplex K M) n).add (bpair M n a b) (bpair M n a' b) := by
  induction a using Quot.ind with | _ z =>
  induction a' using Quot.ind with | _ w =>
  change Cocycle K n at z w
  change cohomologyClass (tensorComplex K M) n (cocycleTensor K M n ((cocycleMod K n).add z w) b) =
    cohomologyClass (tensorComplex K M) n ((cocycleMod (tensorComplex K M) n).add (cocycleTensor K M n z b) (cocycleTensor K M n w b))
  exact congrArg (cohomologyClass (tensorComplex K M) n) (Subtype.ext (taddl z.1 w.1 b))

theorem bpair_addr (a : (cohomologyMod K n).carrier) (b b' : M.carrier) :
    bpair M n a (M.add b b') =
      (cohomologyMod (tensorComplex K M) n).add (bpair M n a b) (bpair M n a b') := by
  induction a using Quot.ind with | _ z =>
  change Cocycle K n at z
  change cohomologyClass (tensorComplex K M) n (cocycleTensor K M n z (M.add b b')) =
    cohomologyClass (tensorComplex K M) n ((cocycleMod (tensorComplex K M) n).add (cocycleTensor K M n z b) (cocycleTensor K M n z b'))
  exact congrArg (cohomologyClass (tensorComplex K M) n) (Subtype.ext (taddr z.1 b b'))

theorem bpair_bal (r : R.carrier) (a : (cohomologyMod K n).carrier) (b : M.carrier) :
    bpair M n ((cohomologyMod K n).smul r a) b = bpair M n a (M.smul r b) := by
  induction a using Quot.ind with | _ z =>
  change Cocycle K n at z
  exact congrArg (cohomologyClass (tensorComplex K M) n) (Subtype.ext (tbal r z.1 b))

theorem bpair_smul (r : R.carrier) (a : (cohomologyMod K n).carrier) (b : M.carrier) :
    bpair M n ((cohomologyMod K n).smul r a) b =
      (cohomologyMod (tensorComplex K M) n).smul r (bpair M n a b) := by
  induction a using Quot.ind with | _ z => rfl

def beta (K : CochainComplex R) (M : RModule R) (n : Nat) :
    LinMap (tensorMod (cohomologyMod K n) M) (cohomologyMod (tensorComplex K M) n) :=
  tlift (bpair M n) (bpair_zero M n) (bpair_addl M n) (bpair_addr M n) (bpair_bal M n) (bpair_smul M n)

theorem beta_spec (K : CochainComplex R) (M : RModule R) (n : Nat) : IsBaseChangeMap K M n (beta K M n) := by
  intro z b
  exact tlift_tmul _ _ _ _ _ _ _ _

end OMA.Aux_mo_177430

namespace OMA.Aux_mo_177430
open OMA.S_mo_177430
universe u
variable {R : S_mo_177430.CommRing.{u}} {C' C C'' : CochainComplex R}
variable {i : CochainMap C' C} {p : CochainMap C C''}

theorem beta_naturality {K L : CochainComplex R} (f : CochainMap K L) (M : RModule R) (n : Nat)
    (x : (tensorMod (cohomologyMod K n) M).carrier) :
    (cohomologyMap (tensorCochainMap f M) n).toFun ((beta K M n).toFun x) =
      (beta L M n).toFun ((tensorMapLeft (cohomologyMap f n) M).toFun x) := by
  apply t_ext (comp (cohomologyMap (tensorCochainMap f M) n) (beta K M n))
    (comp (beta L M n) (tensorMapLeft (cohomologyMap f n) M)) _ x
  intro a b
  induction a using Quot.ind with | _ z =>
  change Cocycle K n at z
  change (cohomologyMap (tensorCochainMap f M) n).toFun
      ((beta K M n).toFun (tmul (cohomologyClass K n z) b)) =
    (beta L M n).toFun (tmul ((cohomologyMap f n).toFun (cohomologyClass K n z)) b)
  rw [beta_spec K M n z b, hm, hm, beta_spec L M n]
  rfl

theorem beta_delta (h : IsShortExact i p) (M : RModule R)
    (hM : IsShortExact (tensorCochainMap i M) (tensorCochainMap p M)) (n : Nat)
    (x : (tensorMod (cohomologyMod C'' n) M).carrier) :
    (delta hM n).toFun ((beta C'' M n).toFun x) =
      (beta C' M (n+1)).toFun ((tensorMapLeft (delta h n) M).toFun x) := by
  apply t_ext (comp (delta hM n) (beta C'' M n)) (comp (beta C' M (n+1)) (tensorMapLeft (delta h n) M)) _ x
  intro a b
  induction a using Quot.ind with | _ z =>
  change Cocycle C'' n at z
  change (delta hM n).toFun ((beta C'' M n).toFun (tmul (cohomologyClass C'' n z) b)) =
    (beta C' M (n+1)).toFun (tmul (cohomologyClass C' (n+1) (deltaCycle h n z)) b)
  rw [beta_spec C'' M n z b, beta_spec C' M (n+1)]
  apply delta_spec hM n _ (tmul (liftC h n z.1) b)
  · change tmul ((p.f n).toFun (liftC h n z.1)) b = tmul z.1 b
    rw [liftC_spec]
  · change tmul ((i.f (n+1)).toFun (deltaCycle h n z).1) b = tmul ((C.d n).toFun (liftC h n z.1)) b
    rw [deltaCycle_spec]

def betaSeq (M : RModule R) (n m : Nat) :
    LinMap (tensorMod (longSeqObjAux C' C C'' n m) M)
      (longSeqObjAux (tensorComplex C' M) (tensorComplex C M) (tensorComplex C'' M) n m) :=
  match m with
  | 0 => beta C' M n
  | 1 => beta C M n
  | 2 => beta C'' M n
  | m+3 => betaSeq M (n+1) m

theorem betaSeq_spec (M : RModule R) (n m : Nat) :
    IsBaseChangeSeqAux M n m (betaSeq (C' := C') (C := C) (C'' := C'') M n m) := by
  match m with
  | 0 => exact beta_spec C' M n
  | 1 => exact beta_spec C M n
  | 2 => exact beta_spec C'' M n
  | m+3 => exact betaSeq_spec M (n+1) m

theorem betaSeq_comm (h : IsShortExact i p) (M : RModule R)
    (hM : IsShortExact (tensorCochainMap i M) (tensorCochainMap p M)) (n m : Nat)
    (x : (tensorMod (longSeqObjAux C' C C'' n m) M).carrier) :
    (longSeqDiffAux (tensorCochainMap i M) (tensorCochainMap p M) (delta hM) n m).toFun
      ((betaSeq M n m).toFun x) =
    (betaSeq M n (m+1)).toFun ((tensorMapLeft (longSeqDiffAux i p (delta h) n m) M).toFun x) := by
  match m with
  | 0 => exact beta_naturality i M n x
  | 1 => exact beta_naturality p M n x
  | 2 => exact beta_delta h M hM n x
  | m+3 => exact betaSeq_comm h M hM (n+1) m x

noncomputable def betaMap (h : IsShortExact i p) (M : RModule R)
    (hM : IsShortExact (tensorCochainMap i M) (tensorCochainMap p M)) :
    CochainMap (tensorComplex (longC h) M) (longC hM) :=
  ⟨betaSeq M 0, betaSeq_comm h M hM 0⟩

end OMA.Aux_mo_177430

namespace OMA.Aux_mo_177430
open OMA.S_mo_177430
universe u
variable {R : S_mo_177430.CommRing.{u}} {A B : RModule R}

def zeroMap (A B : RModule R) : LinMap A B :=
  ⟨fun _ => B.zero, fun _ _ => (B.zero_add _).symm, fun _ _ => (sz _).symm⟩

def idMap (A : RModule R) : LinMap A A := ⟨id, fun _ _ => rfl, fun _ _ => rfl⟩

def trivialMod (R : S_mo_177430.CommRing.{u}) : RModule R where
  carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  smul := fun _ _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_comm := fun _ _ => rfl
  neg_add_cancel := fun _ => rfl
  one_smul := fun _ => rfl
  mul_smul := fun _ _ _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl

theorem tsub (h : ∀ a : A.carrier, a = A.zero) (x : (tensorMod A B).carrier) :
    x = (tensorMod A B).zero := by
  induction x using Quot.ind with | _ l =>
  induction l with
  | nil => rfl
  | cons p t ih =>
    change (tensorMod A B).add (tmul p.1 p.2) (Quot.mk (TensorRel A B) t) = _
    erw [h p.1, tmzero, (tensorMod A B).zero_add]
    exact ih

theorem tid (A B : RModule R) (x : (tensorMod A B).carrier) :
    (tensorMapLeft (idMap A) B).toFun x = x := by
  induction x using Quot.ind with | _ l =>
  change Quot.mk (TensorRel A B) (l.map fun p => (p.1,p.2)) = Quot.mk (TensorRel A B) l
  congr 1
  induction l with
  | nil => rfl
  | cons p t ih => simp only [List.map, ih]

theorem tzeroMap (A B D : RModule R) (x : (tensorMod A D).carrier) :
    (tensorMapLeft (zeroMap A B) D).toFun x = (tensorMod B D).zero := by
  apply t_ext (tensorMapLeft (zeroMap A B) D) (zeroMap (tensorMod A D) (tensorMod B D)) _ x
  intro a b
  exact tmzero b

def ringOf (T : Type u) [_root_.CommRing T] : S_mo_177430.CommRing.{u} :=
  ⟨T, 0, 1, (·+·), Neg.neg, (·*·), add_assoc, zero_add, add_comm, neg_add_cancel, mul_assoc, one_mul, mul_comm, mul_add⟩

def moduleOf (T V : Type u) [_root_.CommRing T] [AddCommGroup V] [Module T V] : RModule (ringOf T) :=
  ⟨V, 0, (·+·), Neg.neg, (fun (r : T) (x : V) => r • x), add_assoc, zero_add, add_comm, neg_add_cancel, one_smul T, (fun (r s : T) (x : V) => mul_smul r s x), (fun (r : T) (x y : V) => smul_add r x y), (fun (r s : T) (x : V) => add_smul r s x)⟩

abbrev rZ : S_mo_177430.CommRing.{u} := ringOf (ULift.{u} ℤ)
abbrev zMod : RModule rZ.{u} := moduleOf (ULift.{u} ℤ) (ULift.{u} ℤ)
abbrev mTwo : RModule rZ.{u} := moduleOf (ULift.{u} ℤ) (ULift.{u} (ZMod 2))

def twice : LinMap zMod.{u} zMod.{u} where
  toFun x := zMod.add x x
  map_add x y := by
    change ULift.{u} ℤ at x y
    change (x + y) + (x + y) = (x + x) + (y + y)
    abel
  map_smul r x := by
    change ULift.{u} ℤ at r x
    change (r • x) + (r • x) = r • (x + x)
    rw [smul_add]

def exA : CochainComplex rZ.{u} where
  obj | 0 => trivialMod rZ | _+1 => zMod
  d _n := zeroMap _ _
  d_comp_d := fun _ _ => rfl

def exB : CochainComplex rZ.{u} where
  obj _ := zMod
  d | 0 => twice | _+1 => zeroMap _ _
  d_comp_d n x := by cases n <;> rfl

def exD : CochainComplex rZ.{u} where
  obj | 0 => zMod | _+1 => trivialMod rZ
  d _n := zeroMap _ _
  d_comp_d := fun _ _ => rfl

def exi : CochainMap exA.{u} exB.{u} where
  f | 0 => zeroMap _ _ | _+1 => idMap _
  comm n x := by cases n <;> rfl

def exp : CochainMap exB.{u} exD.{u} where
  f | 0 => idMap _ | _+1 => zeroMap _ _
  comm n x := by cases n <;> rfl

theorem ex_short : IsShortExact exi.{u} exp.{u} where
  u_inj n x y h := by
    cases n with
    | zero => rfl
    | succ n => exact h
  v_surj n z := by
    cases n with
    | zero => exact ⟨z, rfl⟩
    | succ n => exact ⟨(exB.obj (n+1)).zero,rfl⟩
  exact n y := by
    cases n with
    | zero =>
      change y = zMod.zero ↔ ∃ x : (trivialMod rZ).carrier, zMod.zero = y
      exact ⟨fun h => ⟨PUnit.unit,h.symm⟩, fun ⟨_,h⟩ => h.symm⟩
    | succ n =>
      exact ⟨fun _ => ⟨y,rfl⟩, fun _ => rfl⟩

theorem ex_tensor_short (N : RModule rZ.{u}) :
    IsShortExact (tensorCochainMap exi N) (tensorCochainMap exp N) where
  u_inj n x y h := by
    cases n with
    | zero => exact (tsub (fun _ => rfl) x).trans (tsub (fun _ => rfl) y).symm
    | succ n =>
      change (tensorMapLeft (idMap zMod) N).toFun x = (tensorMapLeft (idMap zMod) N).toFun y at h
      erw [tid, tid] at h
      exact h
  v_surj n z := by
    cases n with
    | zero => exact ⟨z, tid _ _ z⟩
    | succ n =>
      exact ⟨(tensorMod zMod N).zero, (tzeroMap _ _ _ _).trans (tsub (fun _ => rfl) z).symm⟩
  exact n y := by
    cases n with
    | zero =>
      change (tensorMapLeft (idMap zMod) N).toFun y = (tensorMod zMod N).zero ↔
        ∃ x : (tensorMod (trivialMod rZ) N).carrier, (tensorMapLeft (zeroMap (trivialMod rZ) zMod) N).toFun x = y
      erw [tid]
      exact ⟨fun h => ⟨(tensorMod (trivialMod rZ) N).zero, (tzeroMap _ _ _ _).trans h.symm⟩,
        fun ⟨x,h⟩ => h.symm.trans (tzeroMap _ _ _ x)⟩
    | succ n =>
      change (tensorMapLeft (zeroMap zMod (trivialMod rZ)) N).toFun y = (tensorMod (trivialMod rZ) N).zero ↔
        ∃ x : (tensorMod zMod N).carrier, (tensorMapLeft (idMap zMod) N).toFun x = y
      exact ⟨fun _ => ⟨y,tid _ _ y⟩, fun _ => tzeroMap _ _ _ y⟩

end OMA.Aux_mo_177430

namespace OMA.Aux_mo_177430
open OMA.S_mo_177430
universe u

def dEval : LinMap (cohomologyMod exD.{u} 0) zMod.{u} where
  toFun := Quot.lift (fun z : Cocycle exD 0 => z.1)
    (fun z w h => (diffzero (A := zMod) z.1 w.1).1 h)
  map_add := by
    intro a b
    induction a using Quot.ind with | _ z =>
    induction b using Quot.ind with | _ w => rfl
  map_smul := by
    intro r a
    induction a using Quot.ind with | _ z => rfl

def evalPair (a : (cohomologyMod exD.{u} 0).carrier) (b : mTwo.{u}.carrier) : mTwo.{u}.carrier :=
  mTwo.smul (dEval.toFun a) b

def detector : LinMap (tensorMod (cohomologyMod exD.{u} 0) mTwo.{u}) mTwo.{u} :=
  tlift evalPair
    (fun b => by unfold evalPair; rw [lz dEval]; exact zs b)
    (fun a a' b => by unfold evalPair; rw [dEval.map_add]; exact mTwo.add_smul _ _ _)
    (fun a b b' => mTwo.smul_add _ _ _)
    (fun r a b => by
      unfold evalPair
      rw [dEval.map_smul]
      change mTwo.smul (rZ.mul r (dEval.toFun a)) b = mTwo.smul (dEval.toFun a) (mTwo.smul r b)
      erw [rZ.mul_comm, mTwo.mul_smul])
    (fun r a b => by
      unfold evalPair
      rw [dEval.map_smul]
      exact mTwo.mul_smul _ _ _)

theorem exB_H0_zero (x : (cohomologyMod exB.{u} 0).carrier) :
    x = (cohomologyMod exB 0).zero := by
  induction x using Quot.ind with | _ z =>
  change Cocycle exB 0 at z
  change cohomologyClass exB 0 z = _
  apply (hzero z).2
  have h := z.2
  change zMod.add z.1 z.1 = zMod.zero at h
  have hh := congrArg ULift.down h
  change z.1.down + z.1.down = 0 at hh
  change z.1 = zMod.zero
  apply ULift.ext
  change z.1.down = 0
  omega

def dOne : Cocycle exD.{u} 0 :=
  ⟨ULift.up 1, rfl⟩

def aOne : Cocycle exA.{u} 1 :=
  ⟨ULift.up 1, rfl⟩

def aTwo : Cocycle exA.{u} 1 :=
  ⟨ULift.up 2, rfl⟩

def badTensor : (tensorMod (cohomologyMod exD.{u} 0) mTwo.{u}).carrier :=
  tmul (cohomologyClass exD 0 dOne) (ULift.up 1)

theorem badTensor_ne : badTensor.{u} ≠ (tensorMod (cohomologyMod exD 0) mTwo).zero := by
  intro h
  have hh := congrArg detector.toFun h
  change detector.toFun (tmul (cohomologyClass exD 0 dOne) (ULift.up 1)) = _ at hh
  rw [lz detector] at hh
  have he : detector.{u}.toFun (badTensor.{u}) = ULift.up 1 := by
    rfl
  change detector.toFun badTensor = mTwo.zero at hh
  rw [he] at hh
  have hh' := congrArg ULift.down hh
  change (1 : ZMod 2) = 0 at hh'
  exact one_ne_zero hh'

theorem tmul_zero_right {R : S_mo_177430.CommRing.{u}} {A B : RModule R} (a : A.carrier) :
    tmul a B.zero = (tensorMod A B).zero := by
  have h := tbal (A := A) (B := B) R.zero a B.zero
  rw [zs, zs, tmzero] at h
  exact h.symm

theorem bad_delta (δ : LinMap (cohomologyMod exD.{u} 0) (cohomologyMod exA.{u} 1))
    (hδ : IsConnectingHom exi exp 0 δ) :
    (tensorMapLeft δ mTwo).toFun badTensor = (tensorMod (cohomologyMod exA 1) mTwo).zero := by
  have h : δ.toFun (cohomologyClass exD 0 dOne) = cohomologyClass exA 1 aTwo :=
    hδ dOne (ULift.up 1) aTwo rfl rfl
  change tmul (N := mTwo) (δ.toFun (cohomologyClass exD 0 dOne)) (ULift.up 1) = _
  rw [h]
  have ha : cohomologyClass exA.{u} 1 aTwo = (cohomologyMod exA 1).smul (ULift.up 2) (cohomologyClass exA 1 aOne) := rfl
  erw [ha, tbal]
  have hz : mTwo.{u}.smul (ULift.up 2) (ULift.up 1) = mTwo.zero := by
    apply ULift.ext
    change (2 : ℤ) • (1 : ZMod 2) = 0
    decide
  erw [hz, tmul_zero_right]

end OMA.Aux_mo_177430

open OMA.S_mo_177430 OMA.Aux_mo_177430 in
theorem OMA.solution : type_of% @OMA.S_mo_177430.main := by
  constructor
  · intro R M C' C C'' i p h hM
    refine ⟨delta h, delta hM, long_comp h 0, long_comp hM 0, ?_⟩
    exact ⟨delta_spec h, delta_spec hM, long_exact h, long_exact hM, betaMap h M hM, betaSeq_spec M 0⟩
  · refine ⟨rZ, mTwo, exA, exB, exD, exi, exp, ex_short, ex_tensor_short mTwo, ?_⟩
    intro δ hc hd he
    have hh := (he.2 1 badTensor).mp (bad_delta (δ 0) (hd 0))
    obtain ⟨x, hx⟩ := hh
    have hx0 : x = (tensorMod (cohomologyMod exB 0) mTwo).zero := tsub exB_H0_zero x
    have hzero' : (tensorMapLeft (cohomologyMap exp 0) mTwo).toFun x =
        (tensorMod (cohomologyMod exD 0) mTwo).zero := by
      rw [hx0]
      exact lz _
    exact badTensor_ne (hx.symm.trans hzero')
