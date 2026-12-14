import OMAStatements.S_mo_26108
import Mathlib.Tactic

open OMA.S_mo_26108

namespace OMA.P_mo_26108
universe u
variable {C : CartCat.{u}} {X Y T Z : C.Obj}

@[local simp] lemma ic (f : C.Hom X Y) : C.comp (C.id Y) f = f := C.id_comp f
@[local simp] lemma ci (f : C.Hom X Y) : C.comp f (C.id X) = f := C.comp_id f
@[local simp] lemma fp (f : C.Hom T X) (g : C.Hom T Y) :
    C.comp (C.fst X Y) (C.pair f g) = f := C.fst_pair f g
@[local simp] lemma sp (f : C.Hom T X) (g : C.Hom T Y) :
    C.comp (C.snd X Y) (C.pair f g) = g := C.snd_pair f g
@[local simp] lemma tt (h : C.Hom T C.term) : h = C.toTerm T := C.toTerm_unique h
@[local simp] lemma pu (h : C.Hom T (C.prod X Y)) :
    C.pair (C.comp (C.fst X Y) h) (C.comp (C.snd X Y) h) = h := C.pair_unique h
@[local simp] lemma pc (f : C.Hom T X) (g : C.Hom T Y) (h : C.Hom Z T) :
    C.comp (C.pair f g) h = C.pair (C.comp f h) (C.comp g h) := by
  conv_lhs => rw [← C.pair_unique (C.comp (C.pair f g) h)]
  simp [← C.comp_assoc]
@[local simp] lemma pm (f : C.Hom X Y) (g : C.Hom T Z) {W : C.Obj}
    (a : C.Hom W X) (b : C.Hom W T) :
    C.comp (prodMap C f g) (C.pair a b) = C.pair (C.comp f a) (C.comp g b) := by
  simp [prodMap, C.comp_assoc]

def ringAt (R : CommRingObj C X) (T : C.Obj) : OrdinaryCommRing (C.Hom T X) where
  add f g := C.comp R.add (C.pair f g)
  zero := C.comp R.zero (C.toTerm T)
  neg f := C.comp R.neg f
  mul f g := C.comp R.mul (C.pair f g)
  one := C.comp R.one (C.toTerm T)
  add_assoc a b c := by
    simpa [prodMap, C.comp_assoc] using congrArg (fun h => C.comp h (C.pair (C.pair a b) c)) R.add_assoc
  add_comm a b := by
    simpa [swap, C.comp_assoc] using congrArg (fun h => C.comp h (C.pair a b)) R.add_comm.symm
  zero_add a := by
    simpa [C.comp_assoc] using congrArg (fun h => C.comp h a) R.zero_add
  add_neg a := by
    simpa [C.comp_assoc] using congrArg (fun h => C.comp h a) R.add_neg
  mul_assoc a b c := by
    simpa [prodMap, C.comp_assoc] using congrArg (fun h => C.comp h (C.pair (C.pair a b) c)) R.mul_assoc
  mul_comm a b := by
    simpa [swap, C.comp_assoc] using congrArg (fun h => C.comp h (C.pair a b)) R.mul_comm.symm
  one_mul a := by
    simpa [C.comp_assoc] using congrArg (fun h => C.comp h a) R.one_mul
  right_distrib a b c := by
    simpa [prodMap, C.comp_assoc] using congrArg (fun h => C.comp h (C.pair (C.pair a b) c)) R.right_distrib

def toNat (R : CommRingObj C X) : NatCommRing C X where
  ringAt := ringAt R
  precomp_add a f g := by simp [ringAt, C.comp_assoc]
  precomp_zero a := by simp [ringAt, C.comp_assoc]
  precomp_neg a f := by simp [ringAt, C.comp_assoc]
  precomp_mul a f g := by simp [ringAt, C.comp_assoc]
  precomp_one a := by simp [ringAt, C.comp_assoc]

variable (N : NatCommRing C X)
@[local simp] lemma na (a b : C.Hom T X) :
    C.comp ((N.ringAt (C.prod X X)).add (C.fst X X) (C.snd X X)) (C.pair a b) =
      (N.ringAt T).add a b := by rw [N.precomp_add]; simp
@[local simp] lemma nm (a b : C.Hom T X) :
    C.comp ((N.ringAt (C.prod X X)).mul (C.fst X X) (C.snd X X)) (C.pair a b) =
      (N.ringAt T).mul a b := by rw [N.precomp_mul]; simp

def ofNat (N : NatCommRing C X) : CommRingObj C X where
  add := (N.ringAt (C.prod X X)).add (C.fst X X) (C.snd X X)
  zero := (N.ringAt C.term).zero
  neg := (N.ringAt X).neg (C.id X)
  mul := (N.ringAt (C.prod X X)).mul (C.fst X X) (C.snd X X)
  one := (N.ringAt C.term).one
  add_assoc := by simp [prodMap, N.precomp_add, (N.ringAt _).add_assoc]
  add_comm := by simp [swap, N.precomp_add, (N.ringAt _).add_comm]
  zero_add := by simp [N.precomp_zero, (N.ringAt _).zero_add]
  add_neg := by simp [N.precomp_zero, N.precomp_neg, (N.ringAt _).add_neg]
  mul_assoc := by simp [prodMap, N.precomp_mul, (N.ringAt _).mul_assoc]
  mul_comm := by simp [swap, N.precomp_mul, (N.ringAt _).mul_comm]
  one_mul := by simp [N.precomp_one, (N.ringAt _).one_mul]
  right_distrib := by simp [prodMap, N.precomp_add, (N.ringAt _).right_distrib]

lemma inverse₁ (R : CommRingObj C X) : ofNat (toNat R) = R := by
  have hp : C.pair (C.fst X X) (C.snd X X) = C.id (C.prod X X) := by
    simpa only [C.comp_id] using C.pair_unique (C.id (C.prod X X))
  have ht : C.toTerm C.term = C.id C.term := (C.toTerm_unique (C.id C.term)).symm
  cases R
  simp only [ofNat, toNat, ringAt, hp, ht, ci]

lemma ordinaryExt {A : Type u} (r s : OrdinaryCommRing A)
    (ha : r.add = s.add) (hz : r.zero = s.zero) (hn : r.neg = s.neg)
    (hm : r.mul = s.mul) (ho : r.one = s.one) : r = s := by
  cases r; cases s; simp_all

lemma natExt (N M : NatCommRing C X) (h : N.ringAt = M.ringAt) : N = M := by
  cases N; cases M
  cases h
  rfl

lemma inverse₂ (N : NatCommRing C X) : toNat (ofNat N) = N := by
  have h : ringAt (ofNat N) = N.ringAt := by
    funext T
    apply ordinaryExt
    · funext a b; simp [ringAt, ofNat]
    · simp [ringAt, ofNat, N.precomp_zero]
    · funext a; simp [ringAt, ofNat, N.precomp_neg]
    · funext a b; simp [ringAt, ofNat]
    · simp [ringAt, ofNat, N.precomp_one]
  exact natExt _ _ h

variable {A : Type u} (r : OrdinaryCommRing A)
lemma cancel (a b c : A) (h : r.add a b = r.add a c) : b = c := by
  have H := congrArg (r.add (r.neg a)) h
  rw [← r.add_assoc, ← r.add_assoc, r.add_comm (r.neg a) a, r.add_neg, r.zero_add, r.zero_add] at H
  exact H
lemma negUnique (a b : A) (h : r.add a b = r.zero) : b = r.neg a :=
  cancel r a b (r.neg a) (h.trans (r.add_neg a).symm)
lemma negneg (a : A) : r.neg (r.neg a) = a := by
  exact (negUnique r (r.neg a) a ((r.add_comm _ _).trans (r.add_neg a))).symm
lemma zeromul (a : A) : r.mul r.zero a = r.zero := by
  have h := r.right_distrib r.zero r.zero a
  rw [r.zero_add] at h
  exact cancel r (r.mul r.zero a) (r.mul r.zero a) r.zero
    (h.symm.trans (by rw [r.add_comm _ r.zero, r.zero_add]))

lemma absneg (R : CommRingObj C X) :
    C.comp R.mul (C.pair (C.comp R.zero (C.toTerm X)) (C.id X)) = C.comp R.zero (C.toTerm X) ∧
    C.comp R.neg R.neg = C.id X ∧ HopfRingDistrib R := by
  refine ⟨zeromul (ringAt R X) (C.id X), ?_, ?_⟩
  · simpa [ringAt] using negneg (ringAt R X) (C.id X)
  · unfold HopfRingDistrib
    rw [R.right_distrib]
    simp [prodMap, diag, C.comp_assoc]

def selfMod (R : CommRingObj C X) : ModuleObj R X where
  add := R.add
  zero := R.zero
  neg := R.neg
  smul := R.mul
  add_assoc := R.add_assoc
  add_comm := R.add_comm
  zero_add := R.zero_add
  add_neg := R.add_neg
  smul_assoc := R.mul_assoc
  one_smul := R.one_mul
  add_smul := R.right_distrib
  smul_add := by
    let r := ringAt R (C.prod X (C.prod X X))
    let a := C.fst X (C.prod X X)
    let b := C.comp (C.fst X X) (C.snd X (C.prod X X))
    let c := C.comp (C.snd X X) (C.snd X (C.prod X X))
    have h : r.mul a (r.add b c) = r.add (r.mul a b) (r.mul a c) := by
      rw [r.mul_comm a, r.right_distrib, r.mul_comm b a, r.mul_comm c a]
    simpa [r, a, b, c, ringAt, prodMap] using h

variable {R : CommRingObj C X} {S : CommRingObj C Y} (φ : RingObjHom R S)
@[local simp] lemma mapA (a b : C.Hom T X) :
    C.comp φ.toHom ((ringAt R T).add a b) =
      (ringAt S T).add (C.comp φ.toHom a) (C.comp φ.toHom b) := by
  simpa [ringAt, C.comp_assoc] using congrArg (fun h => C.comp h (C.pair a b)) φ.map_add
@[local simp] lemma mapZ :
    C.comp φ.toHom (ringAt R T).zero = (ringAt S T).zero := by
  simpa [ringAt, C.comp_assoc] using congrArg (fun h => C.comp h (C.toTerm T)) φ.map_zero
@[local simp] lemma mapM (a b : C.Hom T X) :
    C.comp φ.toHom ((ringAt R T).mul a b) =
      (ringAt S T).mul (C.comp φ.toHom a) (C.comp φ.toHom b) := by
  simpa [ringAt, C.comp_assoc] using congrArg (fun h => C.comp h (C.pair a b)) φ.map_mul
@[local simp] lemma mapN (a : C.Hom T X) :
    C.comp φ.toHom ((ringAt R T).neg a) = (ringAt S T).neg (C.comp φ.toHom a) := by
  apply negUnique
  rw [← mapA, (ringAt R T).add_neg, mapZ]

def kernelIdeal (E : Equalizer C φ.toHom (C.comp S.zero (C.toTerm X))) : IdealObj R E.obj E.inc := by
  have mono : IsMono C E.inc := by
    intro T a b h
    have he : C.comp φ.toHom (C.comp E.inc a) = C.comp (C.comp S.zero (C.toTerm X)) (C.comp E.inc a) := by
      rw [← C.comp_assoc, E.condition, C.comp_assoc]
    exact (E.uniq _ he a rfl).trans (E.uniq _ he b h.symm).symm
  have eqz {T : C.Obj} (a : C.Hom T E.obj) : C.comp φ.toHom (C.comp E.inc a) = (ringAt S T).zero := by
    rw [← C.comp_assoc, E.condition]; simp [ringAt, C.comp_assoc]
  have closed {T : C.Obj} (h : C.Hom T X) (hh : C.comp φ.toHom h = (ringAt S T).zero) :
      C.comp φ.toHom h = C.comp (C.comp S.zero (C.toTerm X)) h := by
    simpa [ringAt, C.comp_assoc] using hh
  let a := E.lift ((ringAt R (C.prod E.obj E.obj)).add (C.comp E.inc (C.fst E.obj E.obj)) (C.comp E.inc (C.snd E.obj E.obj)))
    (closed _ (by simp [eqz, (ringAt S _).zero_add]))
  let z := E.lift (ringAt R C.term).zero (closed _ (mapZ φ))
  let n := E.lift ((ringAt R E.obj).neg E.inc) (closed _ (by
    rw [mapN, ← C.comp_id E.inc, eqz]
    exact (negUnique (ringAt S E.obj) _ _ ((ringAt S E.obj).zero_add _)).symm))
  let m := E.lift ((ringAt R (C.prod X E.obj)).mul (C.fst X E.obj) (C.comp E.inc (C.snd X E.obj)))
    (closed _ (by rw [mapM, eqz, (ringAt S _).mul_comm, zeromul]))
  have ha {T : C.Obj} (h : C.Hom T (C.prod E.obj E.obj)) :
      C.comp E.inc (C.comp a h) = (ringAt R T).add
        (C.comp E.inc (C.comp (C.fst E.obj E.obj) h)) (C.comp E.inc (C.comp (C.snd E.obj E.obj) h)) := by
    rw [← C.comp_assoc, E.fac]; simp [ringAt, C.comp_assoc]
  have hz {T : C.Obj} (h : C.Hom T C.term) :
      C.comp E.inc (C.comp z h) = (ringAt R T).zero := by
    rw [← C.comp_assoc, E.fac]; simp [ringAt, C.comp_assoc]
  have hn {T : C.Obj} (h : C.Hom T E.obj) :
      C.comp E.inc (C.comp n h) = (ringAt R T).neg (C.comp E.inc h) := by
    rw [← C.comp_assoc, E.fac]; simp [ringAt, C.comp_assoc]
  have hm {T : C.Obj} (h : C.Hom T (C.prod X E.obj)) :
      C.comp E.inc (C.comp m h) = (ringAt R T).mul
        (C.comp (C.fst X E.obj) h) (C.comp E.inc (C.comp (C.snd X E.obj) h)) := by
    rw [← C.comp_assoc, E.fac]; simp [ringAt, C.comp_assoc]
  have hzero : C.comp E.inc z = R.zero := by
    change C.comp E.inc z = _
    rw [E.fac]; simp only [ringAt, ← (C.toTerm_unique (C.id C.term)), ci]
  have hneg : C.comp E.inc n = (ringAt R E.obj).neg E.inc := E.fac _ _
  refine ⟨⟨a, z, n, m, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, mono, ?_, hzero, ?_⟩
  · apply mono
    simp [ha, prodMap, C.comp_assoc, (ringAt R _).add_assoc]
  · apply mono
    rw [ha, swap, fp, sp]
    exact ((ringAt R _).add_comm _ _).trans (E.fac _ _).symm
  · apply mono
    simp [ha, hz, (ringAt R _).zero_add]
  · apply mono
    simp [ha, hz, hneg, (ringAt R _).add_neg]
  · apply mono
    simp [hm, prodMap, C.comp_assoc, ringAt]
    simpa [ringAt] using (ringAt R (C.prod (C.prod X X) E.obj)).mul_assoc
      (C.comp (C.fst X X) (C.fst (C.prod X X) E.obj))
      (C.comp (C.snd X X) (C.fst (C.prod X X) E.obj))
      (C.comp E.inc (C.snd (C.prod X X) E.obj))
  · apply mono
    rw [hm]; simp only [fp, sp, ic, ci]
    exact (ringAt R E.obj).one_mul E.inc
  · apply mono
    simp [hm, ha, prodMap, C.comp_assoc]
    rw [(ringAt R _).mul_comm _ ((ringAt R _).add _ _), (ringAt R _).right_distrib,
      (ringAt R _).mul_comm _ (C.fst _ _), (ringAt R _).mul_comm _ (C.fst _ _)]
  · apply mono
    simp [hm, ha, prodMap, C.comp_assoc, ringAt]
    simpa [ringAt] using (ringAt R (C.prod (C.prod X X) E.obj)).right_distrib
      (C.comp (C.fst X X) (C.fst (C.prod X X) E.obj))
      (C.comp (C.snd X X) (C.fst (C.prod X X) E.obj))
      (C.comp E.inc (C.snd (C.prod X X) E.obj))
  · change C.comp E.inc a = _
    rw [E.fac]
    rfl
  · change C.comp E.inc m = _
    rw [E.fac]
    simp [ringAt, prodMap]

def idHom (R : CommRingObj C X) : RingObjHom R R where
  toHom := C.id X
  map_add := by
    have hp : C.pair (C.fst X X) (C.snd X X) = C.id (C.prod X X) := by
      simpa only [C.comp_id] using C.pair_unique (C.id (C.prod X X))
    simp only [prodMap, ic, hp, ci]
  map_zero := by simp
  map_mul := by
    have hp : C.pair (C.fst X X) (C.snd X X) = C.id (C.prod X X) := by
      simpa only [C.comp_id] using C.pair_unique (C.id (C.prod X X))
    simp only [prodMap, ic, hp, ci]
  map_one := by simp

def compHom {Q : CommRingObj C Z} (g : RingObjHom S Q) (f : RingObjHom R S) : RingObjHom R Q where
  toHom := C.comp g.toHom f.toHom
  map_add := by
    rw [C.comp_assoc, f.map_add, ← C.comp_assoc, g.map_add, C.comp_assoc]
    simp [prodMap, C.comp_assoc]
  map_zero := by rw [C.comp_assoc, f.map_zero, g.map_zero]
  map_mul := by
    rw [C.comp_assoc, f.map_mul, ← C.comp_assoc, g.map_mul, C.comp_assoc]
    simp [prodMap, C.comp_assoc]
  map_one := by rw [C.comp_assoc, f.map_one, g.map_one]

lemma locIso (U : ∀ {T : C.Obj}, C.Hom T X → Prop) (L K : Localization R U) :
    ∃ (f : RingObjHom L.target K.target) (g : RingObjHom K.target L.target),
      C.comp g.toHom f.toHom = C.id L.targetObj ∧ C.comp f.toHom g.toHom = C.id K.targetObj := by
  let f := L.desc K.target K.toLoc K.inverts
  let g := K.desc L.target L.toLoc L.inverts
  have h (L K : Localization R U) :
      C.comp (K.desc L.target L.toLoc L.inverts).toHom (L.desc K.target K.toLoc K.inverts).toHom =
        C.id L.targetObj := by
    let f := L.desc K.target K.toLoc K.inverts
    let g := K.desc L.target L.toLoc L.inverts
    have h₁ : C.comp (compHom g f).toHom L.toLoc.toHom = L.toLoc.toHom := by
      simp only [compHom, C.comp_assoc, f, L.desc_comp, g, K.desc_comp]
    exact (L.desc_uniq _ _ L.inverts (compHom g f) h₁).trans
      (L.desc_uniq _ _ L.inverts (idHom L.target) (C.id_comp _)).symm
  exact ⟨f, g, h L K, h K L⟩

def intRing : CommRingObj typeCartCat Int where
  add := ⟨fun p => p.1 + p.2⟩
  zero := ⟨fun _ => 0⟩
  neg := ⟨fun x => -x⟩
  mul := ⟨fun p => p.1 * p.2⟩
  one := ⟨fun _ => 1⟩
  add_assoc := by apply ULift.ext; funext p; exact Int.add_assoc _ _ _
  add_comm := by apply ULift.ext; funext p; exact Int.add_comm _ _
  zero_add := by apply ULift.ext; funext p; exact Int.zero_add _
  add_neg := by apply ULift.ext; funext p; simp [typeCartCat]
  mul_assoc := by apply ULift.ext; funext p; exact Int.mul_assoc _ _ _
  mul_comm := by apply ULift.ext; funext p; exact Int.mul_comm _ _
  one_mul := by apply ULift.ext; funext p; exact Int.one_mul _
  right_distrib := by apply ULift.ext; funext p; exact Int.add_mul _ _ _

end OMA.P_mo_26108

open OMA.P_mo_26108

theorem OMA.solution : type_of% @OMA.S_mo_26108.main := by
  refine ⟨fun C X R => absneg R, fun C X => ⟨toNat, ofNat, inverse₁, inverse₂⟩,
    fun C X R => ⟨selfMod R, rfl⟩, fun C X Y R S φ E => ⟨kernelIdeal φ E⟩,
    fun C X R U L K => locIso U L K, ⟨intRing⟩⟩
