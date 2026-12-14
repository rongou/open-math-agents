import OMAStatements.S_mo_279637
import Mathlib
-- Credit: @pankajarm

namespace OMA.X186w4C

open OMA.S_mo_279637

theorem inv_iff (x y : SignedGen) : isInversePair x y = true ↔ y = x.neg := by
  rcases x with ⟨g, s⟩; rcases y with ⟨g', s'⟩
  cases g <;> cases g' <;> cases s <;> cases s' <;> decide

theorem neg_neg' (x : SignedGen) : x.neg.neg = x := by
  rcases x with ⟨g, s⟩; cases s <;> rfl

theorem inv_neg (x : SignedGen) : isInversePair x x.neg = true := (inv_iff _ _).mpr rfl

theorem red_tail {x : SignedGen} {l : List SignedGen} (h : IsReduced (x :: l)) : IsReduced l := by
  cases l with
  | nil => trivial
  | cons y r => exact h.2

theorem red_nil : IsReduced [] := trivial

theorem consRed_nil (x : SignedGen) : consRed x [] = [x] := rfl

theorem consRed_cons (x y : SignedGen) (r : List SignedGen) :
    consRed x (y :: r) = if isInversePair x y then r else x :: y :: r := rfl

theorem consRed_of_red {x : SignedGen} {l : List SignedGen} (h : IsReduced (x :: l)) :
    consRed x l = x :: l := by
  cases l with
  | nil => rfl
  | cons y r =>
    have : isInversePair x y = false := h.1
    rw [consRed_cons, this]; rfl

theorem consRed_red (x : SignedGen) {w : List SignedGen} (h : IsReduced w) :
    IsReduced (consRed x w) := by
  cases w with
  | nil => trivial
  | cons y r =>
    rw [consRed_cons]
    split
    · exact red_tail h
    · next hn => exact ⟨by simpa using hn, h⟩

theorem mulRed_red (u : List SignedGen) {w : List SignedGen} (h : IsReduced w) :
    IsReduced (mulRed u w) := by
  induction u with
  | nil => exact h
  | cons x xs ih => exact consRed_red x ih

theorem cancel_pair {x y : SignedGen} (hxy : isInversePair x y = true) {w : List SignedGen}
    (h : IsReduced w) : consRed x (consRed y w) = w := by
  rw [inv_iff] at hxy
  subst hxy
  cases w with
  | nil => rw [consRed_nil, consRed_cons, if_pos (inv_neg x)]
  | cons z r =>
    by_cases hz : isInversePair x.neg z = true
    · rw [consRed_cons, if_pos hz]
      rw [inv_iff, neg_neg'] at hz
      subst hz
      exact consRed_of_red h
    · rw [consRed_cons, if_neg hz, consRed_cons, if_pos (inv_neg x)]

theorem mulRed_append (u v w : List SignedGen) : mulRed (u ++ v) w = mulRed u (mulRed v w) := by
  induction u with
  | nil => rfl
  | cons x xs ih => simp [mulRed, ih]

theorem mulRed_consRed (x : SignedGen) (r : List SignedGen) {w : List SignedGen}
    (h : IsReduced w) : mulRed (consRed x r) w = consRed x (mulRed r w) := by
  cases r with
  | nil => rfl
  | cons y rest =>
    rw [consRed_cons]
    split
    · next hxy =>
      show mulRed rest w = consRed x (consRed y (mulRed rest w))
      rw [cancel_pair hxy (mulRed_red _ h)]
    · rfl

theorem mulRed_assoc (u v : List SignedGen) {w : List SignedGen} (h : IsReduced w) :
    mulRed (mulRed u v) w = mulRed u (mulRed v w) := by
  induction u with
  | nil => rfl
  | cons x xs ih => simp only [mulRed]; rw [mulRed_consRed x _ h, ih]

theorem mulRed_nil : ∀ (w : List SignedGen), IsReduced w → mulRed w [] = w
  | [], _ => rfl
  | x :: xs, h => by
    simp only [mulRed]; rw [mulRed_nil xs (red_tail h), consRed_of_red h]

def invW (u : List SignedGen) : List SignedGen := (u.map SignedGen.neg).reverse

theorem invW_cons (x : SignedGen) (xs : List SignedGen) :
    invW (x :: xs) = invW xs ++ [x.neg] := by simp [invW]

theorem mulRed_inv_left (u : List SignedGen) {w : List SignedGen} (h : IsReduced w) :
    mulRed (invW u ++ u) w = w := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    rw [invW_cons, List.append_assoc, mulRed_append]
    simp only [List.singleton_append, mulRed]
    have hp : isInversePair x.neg x = true := by
      have := inv_neg x.neg; rwa [neg_neg'] at this
    rw [cancel_pair hp (mulRed_red _ h), ← mulRed_append, ih]

instance : Mul FreeWord := ⟨fun u v => ⟨mulRed u.1 v.1, mulRed_red _ v.2⟩⟩
instance : One FreeWord := ⟨⟨[], trivial⟩⟩
instance : Inv FreeWord := ⟨fun u => ⟨mulRed (invW u.1) [], mulRed_red _ red_nil⟩⟩

instance freeGroupInst : Group FreeWord :=
  Group.ofLeftAxioms
    (fun a b c => Subtype.ext (mulRed_assoc a.1 b.1 c.2))
    (fun a => rfl)
    (fun a => by
      obtain ⟨l, hl⟩ := a
      apply Subtype.ext
      show mulRed (mulRed (invW l) []) l = []
      rw [mulRed_assoc _ _ hl]
      show mulRed (invW l) l = []
      rw [show mulRed (invW l) l = mulRed (invW l) (mulRed l []) by rw [mulRed_nil l hl],
        ← mulRed_append, mulRed_inv_left _ red_nil])


abbrev ofGroup (α : Type) [Group α] : Grp where
  Carrier := α
  mul := (· * ·)
  one := 1
  inv := (·⁻¹)
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  inv_mul_cancel := inv_mul_cancel
  mul_inv_cancel := mul_inv_cancel

abbrev grpGroup (G : Grp) : Group G.Carrier where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.inv_mul_cancel

section Loop

open Relation

variable {A : Type}

def invL (neg : A → A) (l : List A) : List A := (l.map neg).reverse

structure LoopHyp (neg : A → A) (R : List A → List A → Prop) : Prop where
  nn : ∀ x, neg (neg x) = x
  canc : ∀ u v x, R (u ++ [x, neg x] ++ v) (u ++ v)
  left : ∀ w s t, R s t → R (w ++ s) (w ++ t)
  right : ∀ w s t, R s t → R (s ++ w) (t ++ w)

variable {neg : A → A} {R : List A → List A → Prop}

theorem eqv_left (h : LoopHyp neg R) (w : List A) {s t : List A} (e : EqvGen R s t) :
    EqvGen R (w ++ s) (w ++ t) := by
  induction e with
  | rel x y hr => exact EqvGen.rel _ _ (h.left w _ _ hr)
  | refl => exact EqvGen.refl _
  | symm x y _ ih => exact EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2

theorem eqv_right (h : LoopHyp neg R) (w : List A) {s t : List A} (e : EqvGen R s t) :
    EqvGen R (s ++ w) (t ++ w) := by
  induction e with
  | rel x y hr => exact EqvGen.rel _ _ (h.right w _ _ hr)
  | refl => exact EqvGen.refl _
  | symm x y _ ih => exact EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2

theorem eqv_app (h : LoopHyp neg R) {s s' t t' : List A} (e1 : EqvGen R s s')
    (e2 : EqvGen R t t') : EqvGen R (s ++ t) (s' ++ t') :=
  EqvGen.trans _ _ _ (eqv_right h t e1) (eqv_left h s' e2)

theorem invL_cons (x : A) (xs : List A) : invL neg (x :: xs) = invL neg xs ++ [neg x] := by
  simp [invL]

theorem invL_append (s t : List A) : invL neg (s ++ t) = invL neg t ++ invL neg s := by
  simp [invL]

theorem invL_invL (h : LoopHyp neg R) (l : List A) : invL neg (invL neg l) = l := by
  simp [invL, List.map_reverse, Function.comp_def, h.nn]

theorem inv_left (h : LoopHyp neg R) (l : List A) : EqvGen R (invL neg l ++ l) [] := by
  induction l with
  | nil => exact EqvGen.refl _
  | cons x xs ih =>
    rw [invL_cons]
    have := h.canc (invL neg xs) xs (neg x)
    rw [h.nn] at this
    refine EqvGen.trans _ _ _ (EqvGen.rel _ _ ?_) ih
    simpa using this

theorem inv_right (h : LoopHyp neg R) (l : List A) : EqvGen R (l ++ invL neg l) [] := by
  have := inv_left h (invL neg l)
  rwa [invL_invL h] at this

theorem inv_compat (h : LoopHyp neg R) {s t : List A} (e : EqvGen R s t) :
    EqvGen R (invL neg s) (invL neg t) := by
  have e1 : EqvGen R (invL neg s) (invL neg s ++ (t ++ invL neg t)) := by
    have := eqv_left h (invL neg s) (EqvGen.symm _ _ (inv_right h t))
    simpa using this
  have e2 : EqvGen R (invL neg s ++ (t ++ invL neg t)) (invL neg s ++ (s ++ invL neg t)) :=
    eqv_left h _ (eqv_right h _ (EqvGen.symm _ _ e))
  have e3 : EqvGen R (invL neg s ++ (s ++ invL neg t)) (invL neg t) := by
    have := eqv_right h (invL neg t) (inv_left h s)
    simpa using this
  exact EqvGen.trans _ _ _ e1 (EqvGen.trans _ _ _ e2 e3)

abbrev loopGrp (h : LoopHyp neg R) : Grp where
  Carrier := Quot R
  mul := Quot.map₂ (· ++ ·) (fun a b1 b2 hr => h.left a b1 b2 hr)
    (fun a1 a2 b hr => h.right b a1 a2 hr)
  one := Quot.mk R []
  inv := Quot.lift (fun l => Quot.mk R (invL neg l))
    (fun s t hr => Quot.eqvGen_sound (inv_compat h (EqvGen.rel _ _ hr)))
  mul_assoc := by
    intro a b c
    induction a using Quot.ind; induction b using Quot.ind; induction c using Quot.ind
    exact congrArg (Quot.mk R) (List.append_assoc _ _ _)
  one_mul := by
    intro a; induction a using Quot.ind; rfl
  mul_one := by
    intro a; induction a using Quot.ind
    exact congrArg (Quot.mk R) (List.append_nil _)
  inv_mul_cancel := by
    intro a; induction a using Quot.ind
    exact Quot.eqvGen_sound (inv_left h _)
  mul_inv_cancel := by
    intro a; induction a using Quot.ind
    exact Quot.eqvGen_sound (inv_right h _)

theorem loopGrp_spec (h : LoopHyp neg R) : LoopGrp A R (loopGrp h) :=
  ⟨rfl, fun _ => rfl, fun _ _ _ => rfl⟩

end Loop

theorem pneg_neg (x : SignedPuncGen) : x.neg.neg = x := by
  rcases x with ⟨g, s⟩; cases s <;> rfl

theorem hypW : LoopHyp SignedGen.neg WedgeRel where
  nn := neg_neg'
  canc := WedgeRel.cancel
  left := by
    intro w s t hr
    cases hr with
    | cancel u v x => have := WedgeRel.cancel (w ++ u) v x; simpa using this
  right := by
    intro w s t hr
    cases hr with
    | cancel u v x => have := WedgeRel.cancel u (v ++ w) x; simpa using this

theorem hypP : LoopHyp SignedPuncGen.neg PuncTorusRel where
  nn := pneg_neg
  canc := PuncTorusRel.cancel
  left := by
    intro w s t hr
    cases hr with
    | cancel u v x => have := PuncTorusRel.cancel (w ++ u) v x; simpa using this
    | attach u v => have := PuncTorusRel.attach (w ++ u) v; simpa using this
  right := by
    intro w s t hr
    cases hr with
    | cancel u v x => have := PuncTorusRel.cancel u (v ++ w) x; simpa using this
    | attach u v => have := PuncTorusRel.attach u (v ++ w); simpa using this

theorem hypT : LoopHyp SignedPuncGen.neg TorusRel where
  nn := pneg_neg
  canc := TorusRel.cancel
  left := by
    intro w s t hr
    cases hr with
    | cancel u v x => have := TorusRel.cancel (w ++ u) v x; simpa using this
    | attach u v => have := TorusRel.attach (w ++ u) v; simpa using this
    | fillPuncture u v => have := TorusRel.fillPuncture (w ++ u) v; simpa using this
  right := by
    intro w s t hr
    cases hr with
    | cancel u v x => have := TorusRel.cancel u (v ++ w) x; simpa using this
    | attach u v => have := TorusRel.attach u (v ++ w); simpa using this
    | fillPuncture u v => have := TorusRel.fillPuncture u (v ++ w); simpa using this

abbrev F2 : Grp := ofGroup FreeWord
abbrev GW : Grp := loopGrp hypW
abbrev GP : Grp := loopGrp hypP
abbrev GT : Grp := loopGrp hypT

theorem F2_spec : FreeWordGrp F2 := ⟨rfl, fun _ => rfl, fun _ _ _ => rfl⟩


def compH {G H K : Grp} (f : GrpHom G H) (g : GrpHom H K) : GrpHom G K where
  toFun x := g.toFun (f.toFun x)
  map_one := by rw [f.map_one, g.map_one]
  map_mul x y := by rw [f.map_mul, g.map_mul]

def iotaA : GrpHom intAddGrp F2 where
  toFun n := freeGenA ^ (show Int from n)
  map_one := zpow_zero _
  map_mul m n := zpow_add _ (show Int from m) (show Int from n)

def iotaB : GrpHom intAddGrp F2 where
  toFun n := freeGenB ^ (show Int from n)
  map_one := zpow_zero _
  map_mul m n := zpow_add _ (show Int from m) (show Int from n)

section UP

variable (H : Grp) (fL fR : GrpHom intAddGrp H)

def gimg (x : SignedGen) : H.Carrier :=
  match x.gen, x.sign with
  | Gen2.a, true => fL.toFun (1 : Int)
  | Gen2.a, false => fL.toFun (-1 : Int)
  | Gen2.b, true => fR.toFun (1 : Int)
  | Gen2.b, false => fR.toFun (-1 : Int)

def evalH : List SignedGen → H.Carrier
  | [] => H.one
  | x :: xs => H.mul (gimg H fL fR x) (evalH xs)

variable {H}

theorem hom_pair (f : GrpHom intAddGrp H) (n : Int) :
    H.mul (f.toFun n) (f.toFun (-n)) = H.one := by
  refine (f.map_mul n (-n)).symm.trans ?_
  have : intAddGrp.mul n (-n) = intAddGrp.one := by show n + -n = 0; omega
  rw [this, f.map_one]

theorem hom_pair' (f : GrpHom intAddGrp H) (n : Int) :
    H.mul (f.toFun (-n)) (f.toFun n) = H.one := by
  refine (f.map_mul (-n) n).symm.trans ?_
  have : intAddGrp.mul (-n) n = intAddGrp.one := by show -n + n = 0; omega
  rw [this, f.map_one]

theorem gimg_pair (x : SignedGen) :
    H.mul (gimg H fL fR x) (gimg H fL fR x.neg) = H.one := by
  rcases x with ⟨g, s⟩
  cases g <;> cases s
  · exact hom_pair' fL 1
  · exact hom_pair fL 1
  · exact hom_pair' fR 1
  · exact hom_pair fR 1

theorem evalH_consRed (x : SignedGen) (w : List SignedGen) :
    evalH H fL fR (consRed x w) = H.mul (gimg H fL fR x) (evalH H fL fR w) := by
  cases w with
  | nil => rfl
  | cons y r =>
    rw [consRed_cons]
    split
    · next hxy =>
      rw [inv_iff] at hxy
      subst hxy
      show evalH H fL fR r = H.mul (gimg H fL fR x) (H.mul (gimg H fL fR x.neg) (evalH H fL fR r))
      rw [← H.mul_assoc, gimg_pair, H.one_mul]
    · rfl

theorem evalH_mulRed (u w : List SignedGen) :
    evalH H fL fR (mulRed u w) = H.mul (evalH H fL fR u) (evalH H fL fR w) := by
  induction u with
  | nil => exact (H.one_mul _).symm
  | cons x xs ih =>
    show evalH H fL fR (consRed x (mulRed xs w)) = _
    rw [evalH_consRed, ih]
    exact (H.mul_assoc _ _ _).symm

def phiH : GrpHom F2 H where
  toFun w := evalH H fL fR (show FreeWord from w).1
  map_one := rfl
  map_mul u v := evalH_mulRed fL fR (show FreeWord from u).1 (show FreeWord from v).1

def ap (f : GrpHom intAddGrp H) (n : Int) : H.Carrier := f.toFun n

theorem ap_add (f : GrpHom intAddGrp H) (m n : Int) : ap f (m + n) = H.mul (ap f m) (ap f n) :=
  f.map_mul m n

theorem ap_zero (f : GrpHom intAddGrp H) : ap f 0 = H.one := f.map_one

theorem homs_agree (f g : GrpHom intAddGrp H) (h1 : ap f 1 = ap g 1) :
    ∀ n : Int, ap f n = ap g n := by
  letI := grpGroup H
  intro n
  induction n using Int.induction_on with
  | zero => rw [ap_zero, ap_zero]
  | succ i ih => rw [ap_add f, ap_add g, ih, h1]
  | pred i ih =>
    have e1 := ap_add f (-(i : Int) - 1) 1
    have e2 := ap_add g (-(i : Int) - 1) 1
    rw [show -(i : Int) - 1 + 1 = -(i : Int) by omega] at e1 e2
    rw [ih, e2, h1] at e1
    exact (mul_right_cancel (a := ap g (-(i:Int) - 1)) (b := ap g 1) (c := ap f (-(i:Int) - 1)) e1).symm

def gw (x : SignedGen) : FreeWord := ⟨[x], trivial⟩

theorem gw_eq (x : SignedGen) :
    gw x = (match x.gen, x.sign with
      | Gen2.a, true => iotaA.toFun (1 : Int)
      | Gen2.a, false => iotaA.toFun (-1 : Int)
      | Gen2.b, true => iotaB.toFun (1 : Int)
      | Gen2.b, false => iotaB.toFun (-1 : Int)) := by
  rcases x with ⟨g, s⟩
  cases g <;> cases s
  · show _ = freeGenA ^ (-1 : Int); rw [zpow_neg_one]; rfl
  · show _ = freeGenA ^ (1 : Int); rw [zpow_one]; rfl
  · show _ = freeGenB ^ (-1 : Int); rw [zpow_neg_one]; rfl
  · show _ = freeGenB ^ (1 : Int); rw [zpow_one]; rfl

theorem uniq_psi (psi : GrpHom F2 H)
    (hL : ∀ n, psi.toFun (iotaA.toFun n) = fL.toFun n)
    (hR : ∀ n, psi.toFun (iotaB.toFun n) = fR.toFun n) :
    ∀ (l : List SignedGen) (hl : IsReduced l),
      psi.toFun (show F2.Carrier from (⟨l, hl⟩ : FreeWord)) = evalH H fL fR l := by
  intro l
  induction l with
  | nil => intro hl; exact psi.map_one
  | cons x xs ih =>
    intro hl
    have e : (show F2.Carrier from (⟨x :: xs, hl⟩ : FreeWord)) =
        F2.mul (gw x) (show F2.Carrier from (⟨xs, red_tail hl⟩ : FreeWord)) :=
      Subtype.ext (consRed_of_red hl).symm
    rw [e, psi.map_mul, ih (red_tail hl)]
    show H.mul _ _ = H.mul (gimg H fL fR x) _
    congr 1
    rw [gw_eq]
    rcases x with ⟨g, s⟩
    cases g <;> cases s
    · exact hL _
    · exact hL _
    · exact hR _
    · exact hR _

end UP

theorem F2_free : IsFreeProductZZ F2 iotaA iotaB := by
  intro H fL fR
  refine ⟨phiH fL fR, ⟨?_, ?_⟩, ?_⟩
  · apply homs_agree (compH iotaA (phiH fL fR)) fL
    show evalH H fL fR (freeGenA ^ (1 : Int)).1 = _
    rw [zpow_one]
    exact H.mul_one _
  · apply homs_agree (compH iotaB (phiH fL fR)) fR
    show evalH H fL fR (freeGenB ^ (1 : Int)).1 = _
    rw [zpow_one]
    exact H.mul_one _
  · intro psi hL hR x
    obtain ⟨l, hl⟩ := (show FreeWord from x)
    exact uniq_psi fL fR psi hL hR l hl


open Relation

def isoTrans {G H K : Grp} (e1 : GrpIso G H) (e2 : GrpIso H K) : GrpIso G K where
  toHom := compH e1.toHom e2.toHom
  invHom := compH e2.invHom e1.invHom
  left_inv x := by
    show e1.invHom.toFun (e2.invHom.toFun (e2.toHom.toFun (e1.toHom.toFun x))) = x
    rw [e2.left_inv, e1.left_inv]
  right_inv y := by
    show e2.toHom.toFun (e1.toHom.toFun (e1.invHom.toFun (e2.invHom.toFun y))) = y
    rw [e1.right_inv, e2.right_inv]

def commW : List SignedGen :=
  [⟨Gen2.a, true⟩, ⟨Gen2.b, true⟩, ⟨Gen2.a, false⟩, ⟨Gen2.b, false⟩]

def expandW : SignedPuncGen → List SignedGen
  | ⟨PuncGen.a, s⟩ => [⟨Gen2.a, s⟩]
  | ⟨PuncGen.b, s⟩ => [⟨Gen2.b, s⟩]
  | ⟨PuncGen.c, true⟩ => commW
  | ⟨PuncGen.c, false⟩ => invL SignedGen.neg commW

def expL (l : List SignedPuncGen) : List SignedGen := l.flatMap expandW

theorem expandW_neg (x : SignedPuncGen) :
    expandW x.neg = invL SignedGen.neg (expandW x) := by
  rcases x with ⟨g, s⟩; cases g <;> cases s <;> rfl

theorem expL_append (u v : List SignedPuncGen) : expL (u ++ v) = expL u ++ expL v :=
  List.flatMap_append

theorem expL_compat {s t : List SignedPuncGen} (h : PuncTorusRel s t) :
    EqvGen WedgeRel (expL s) (expL t) := by
  cases h with
  | cancel u v x =>
    have key := eqv_left hypW (expL u) (eqv_right hypW (expL v) (inv_right hypW (expandW x)))
    have e1 : expL (u ++ [x, x.neg] ++ v) = expL u ++ (expandW x ++ invL SignedGen.neg (expandW x) ++ expL v) := by
      simp only [expL_append, ← expandW_neg]
      simp [expL]
    have e2 : expL (u ++ v) = expL u ++ ([] ++ expL v) := by
      simp only [expL_append, List.nil_append]
    rw [e1, e2]
    exact key
  | attach u v =>
    have : expL (u ++ [⟨PuncGen.c, true⟩] ++ v) = expL (u ++ puncCommWord ++ v) := by
      simp only [expL_append]; rfl
    rw [this]; exact EqvGen.refl _

def embW : SignedGen → SignedPuncGen
  | ⟨Gen2.a, s⟩ => ⟨PuncGen.a, s⟩
  | ⟨Gen2.b, s⟩ => ⟨PuncGen.b, s⟩

theorem embW_neg (x : SignedGen) : embW x.neg = (embW x).neg := by
  rcases x with ⟨g, s⟩; cases g <;> rfl

def isoPW : GrpIso GP GW where
  toHom := {
    toFun := Quot.lift (fun l => Quot.mk WedgeRel (expL l))
      (fun _ _ h => Quot.eqvGen_sound (expL_compat h))
    map_one := rfl
    map_mul := by
      intro x y
      induction x using Quot.ind; induction y using Quot.ind
      exact congrArg (Quot.mk WedgeRel) (expL_append _ _) }
  invHom := {
    toFun := Quot.lift (fun l => Quot.mk PuncTorusRel (l.map embW))
      (fun _ _ h => by
        cases h with
        | cancel u v x =>
          apply Quot.sound
          have := PuncTorusRel.cancel (u.map embW) (v.map embW) (embW x)
          simpa [embW_neg] using this)
    map_one := rfl
    map_mul := by
      intro x y
      induction x using Quot.ind; induction y using Quot.ind
      exact congrArg (Quot.mk PuncTorusRel) (List.map_append) }
  left_inv := by
    intro x
    induction x using Quot.ind with
    | mk l =>
      apply Quot.eqvGen_sound
      show EqvGen PuncTorusRel ((expL l).map embW) l
      induction l with
      | nil => exact EqvGen.refl _
      | cons x xs ih =>
        have hx : EqvGen PuncTorusRel ((expandW x).map embW) [x] := by
          have hc : EqvGen PuncTorusRel ((expandW ⟨PuncGen.c, true⟩).map embW)
              [⟨PuncGen.c, true⟩] := by
            apply EqvGen.symm
            apply EqvGen.rel
            have := PuncTorusRel.attach [] []
            exact (by simpa using this : PuncTorusRel [⟨PuncGen.c, true⟩] puncCommWord)
          rcases x with ⟨g, s⟩
          cases g
          · exact EqvGen.refl _
          · exact EqvGen.refl _
          · cases s
            · have := inv_compat hypP hc
              exact this
            · exact hc
        have e : (expL (x :: xs)).map embW = (expandW x).map embW ++ (expL xs).map embW := by
          simp [expL]
        rw [e]
        exact eqv_app hypP hx ih
  right_inv := by
    intro y
    induction y using Quot.ind with
    | mk l =>
      show Quot.mk WedgeRel (expL (l.map embW)) = Quot.mk WedgeRel l
      congr 1
      induction l with
      | nil => rfl
      | cons x xs ih =>
        rw [List.map_cons]
        show expandW (embW x) ++ expL (xs.map embW) = x :: xs
        rw [ih]
        rcases x with ⟨g, s⟩
        cases g <;> rfl

theorem consRed_eqv (x : SignedGen) (r : List SignedGen) :
    EqvGen WedgeRel (consRed x r) (x :: r) := by
  cases r with
  | nil => exact EqvGen.refl _
  | cons y rest =>
    rw [consRed_cons]
    split
    · next hxy =>
      rw [inv_iff] at hxy
      subst hxy
      apply EqvGen.symm; apply EqvGen.rel
      have := WedgeRel.cancel [] rest x
      simpa using this
    · exact EqvGen.refl _

theorem mulRed_eqv (u v : List SignedGen) : EqvGen WedgeRel (mulRed u v) (u ++ v) := by
  induction u with
  | nil => exact EqvGen.refl _
  | cons x xs ih =>
    exact EqvGen.trans _ _ _ (consRed_eqv x _) (eqv_left hypW [x] ih)

def isoWF : GrpIso GW F2 where
  toHom := {
    toFun := Quot.lift (fun l => (⟨mulRed l [], mulRed_red _ red_nil⟩ : FreeWord))
      (fun _ _ h => by
        cases h with
        | cancel u v x =>
          apply Subtype.ext
          show mulRed (u ++ [x, x.neg] ++ v) [] = mulRed (u ++ v) []
          rw [mulRed_append, mulRed_append, mulRed_append]
          show mulRed u (consRed x (consRed x.neg (mulRed v []))) = _
          rw [cancel_pair (inv_neg x) (mulRed_red _ red_nil)])
    map_one := rfl
    map_mul := by
      intro x y
      induction x using Quot.ind; induction y using Quot.ind
      apply Subtype.ext
      show mulRed (_ ++ _) [] = mulRed (mulRed _ []) (mulRed _ [])
      rw [mulRed_append, mulRed_assoc _ _ (mulRed_red _ red_nil)]
      rfl }
  invHom := {
    toFun := fun w => Quot.mk WedgeRel (show FreeWord from w).1
    map_one := rfl
    map_mul := by
      intro u v
      exact Quot.eqvGen_sound (mulRed_eqv _ _) }
  left_inv := by
    intro x
    induction x using Quot.ind with
    | mk l =>
      apply Quot.eqvGen_sound
      have := mulRed_eqv l []
      rwa [List.append_nil] at this
  right_inv := by
    intro y
    exact Subtype.ext (mulRed_nil _ (show FreeWord from y).2)

def isoPF : GrpIso GP F2 := isoTrans isoPW isoWF

theorem nonab : GP.mul puncLoopA puncLoopB ≠ GP.mul puncLoopB puncLoopA := by
  intro h
  have := congrArg (fun q => (show FreeWord from isoPF.toHom.toFun q).1) h
  exact absurd this (by decide)


def ea : SignedPuncGen → Int
  | ⟨PuncGen.a, true⟩ => 1
  | ⟨PuncGen.a, false⟩ => -1
  | _ => 0

def eb : SignedPuncGen → Int
  | ⟨PuncGen.b, true⟩ => 1
  | ⟨PuncGen.b, false⟩ => -1
  | _ => 0

def expT : List SignedPuncGen → Int × Int
  | [] => (0, 0)
  | x :: xs => (ea x + (expT xs).1, eb x + (expT xs).2)

theorem expT_append (u v : List SignedPuncGen) : expT (u ++ v) = expT u + expT v := by
  induction u with
  | nil => simp [expT]
  | cons x xs ih =>
    simp only [List.cons_append, expT, ih, Prod.fst_add, Prod.snd_add]
    ext <;> simp <;> ring

theorem expT_pair (x : SignedPuncGen) : expT [x, x.neg] = 0 := by
  rcases x with ⟨g, s⟩; cases g <;> cases s <;> decide

theorem expT_compat {s t : List SignedPuncGen} (h : TorusRel s t) : expT s = expT t := by
  cases h with
  | cancel u v x => simp only [expT_append, expT_pair, add_zero]
  | attach u v =>
    simp only [expT_append]
    congr 2
  | fillPuncture u v =>
    simp only [expT_append]
    rw [show expT [⟨PuncGen.c, true⟩] = 0 by decide, add_zero]

instance gtGroup : Group GT.Carrier := grpGroup GT

def tA : GT.Carrier := Quot.mk TorusRel [⟨PuncGen.a, true⟩]
def tB : GT.Carrier := Quot.mk TorusRel [⟨PuncGen.b, true⟩]

theorem tcomm : tA * tB = tB * tA := by
  have h : tA * tB * tA⁻¹ * tB⁻¹ = 1 := by
    have e1 : (Quot.mk TorusRel puncCommWord : Quot TorusRel) =
        Quot.mk TorusRel [⟨PuncGen.c, true⟩] :=
      (Quot.sound (by simpa using TorusRel.attach [] [])).symm
    have e2 : (Quot.mk TorusRel [⟨PuncGen.c, true⟩] : Quot TorusRel) = Quot.mk TorusRel [] :=
      Quot.sound (by simpa using TorusRel.fillPuncture [] [])
    exact e1.trans e2
  have h2 := mul_inv_eq_one.mp h
  exact mul_inv_eq_iff_eq_mul.mp h2

def tz : GT.Carrier → Int × Int := Quot.lift expT (fun _ _ h => expT_compat h)

theorem tz_mul (x y : GT.Carrier) : tz (x * y) = tz x + tz y := by
  induction x using Quot.ind; induction y using Quot.ind
  exact expT_append _ _

def tzM : GT.Carrier →* Multiplicative (Int × Int) :=
  MonoidHom.mk' (fun x => Multiplicative.ofAdd (tz x)) (fun x y => by rw [tz_mul]; rfl)

theorem tz_zpow (x : GT.Carrier) (m : Int) : tz (x ^ m) = m • tz x := by
  have := congrArg Multiplicative.toAdd (map_zpow tzM x m)
  simpa [tzM] using this

def zt (p : Int × Int) : GT.Carrier := tA ^ p.1 * tB ^ p.2

theorem zt_add (p q : Int × Int) : zt (p + q) = zt p * zt q := by
  have hc : Commute tA tB := tcomm
  simp only [zt, Prod.fst_add, Prod.snd_add, zpow_add, mul_assoc]
  rw [← mul_assoc (tA ^ q.1) (tB ^ p.2), (hc.zpow_zpow q.1 p.2).eq, mul_assoc]

theorem zt_gen (x : SignedPuncGen) : zt (expT [x]) = Quot.mk TorusRel [x] := by
  have hc : (Quot.mk TorusRel [⟨PuncGen.c, true⟩] : GT.Carrier) = 1 :=
    Quot.sound (by simpa using TorusRel.fillPuncture [] [])
  rcases x with ⟨g, s⟩
  cases g <;> cases s
  · show tA ^ (-1 : Int) * tB ^ (0 : Int) = _
    rw [zpow_zero, mul_one, zpow_neg_one]; rfl
  · show tA ^ (1 : Int) * tB ^ (0 : Int) = _
    rw [zpow_zero, mul_one, zpow_one]; rfl
  · show tA ^ (0 : Int) * tB ^ (-1 : Int) = _
    rw [zpow_zero, one_mul, zpow_neg_one]; rfl
  · show tA ^ (0 : Int) * tB ^ (1 : Int) = _
    rw [zpow_zero, one_mul, zpow_one]; rfl
  · show tA ^ (0 : Int) * tB ^ (0 : Int) = _
    simp only [zpow_zero, one_mul]
    show (1 : GT.Carrier) = (Quot.mk TorusRel [⟨PuncGen.c, true⟩] : GT.Carrier)⁻¹
    rw [hc, inv_one]
  · show tA ^ (0 : Int) * tB ^ (0 : Int) = _
    simp only [zpow_zero, one_mul, hc]

def isoTZ : GrpIso GT (prodGrp intAddGrp intAddGrp) where
  toHom := {
    toFun := tz
    map_one := rfl
    map_mul := tz_mul }
  invHom := {
    toFun := zt
    map_one := by
      show tA ^ (0 : Int) * tB ^ (0 : Int) = 1
      simp
    map_mul := zt_add }
  left_inv := by
    intro x
    induction x using Quot.ind with
    | mk l =>
      induction l with
      | nil => show tA ^ (0 : Int) * tB ^ (0 : Int) = 1; simp
      | cons x xs ih =>
        have e : (Quot.mk TorusRel (x :: xs) : GT.Carrier) =
            Quot.mk TorusRel [x] * Quot.mk TorusRel xs := rfl
        have ih' : zt (tz (Quot.mk TorusRel xs)) = Quot.mk TorusRel xs := ih
        show zt (tz (Quot.mk TorusRel (x :: xs))) = Quot.mk TorusRel (x :: xs)
        rw [e, tz_mul, zt_add, ih']
        show zt (expT [x]) * _ = _
        rw [zt_gen]
  right_inv := by
    intro p
    obtain ⟨m, n⟩ := (show Int × Int from p)
    show tz (tA ^ m * tB ^ n) = (m, n)
    rw [tz_mul, tz_zpow, tz_zpow]
    show m • ((1 : Int), (0 : Int)) + n • ((0 : Int), (1 : Int)) = (m, n)
    ext <;> simp

theorem comm_of_iso {G H : Grp} (e : GrpIso G H) (hH : ∀ x y, H.mul x y = H.mul y x) :
    ∀ x y, G.mul x y = G.mul y x := by
  intro x y
  rw [← e.left_inv (G.mul x y), ← e.left_inv (G.mul y x), e.toHom.map_mul, e.toHom.map_mul, hH]

theorem zz_comm : ∀ x y : (prodGrp intAddGrp intAddGrp).Carrier,
    (prodGrp intAddGrp intAddGrp).mul x y = (prodGrp intAddGrp intAddGrp).mul y x := by
  intro x y
  obtain ⟨a, b⟩ := (show Int × Int from x)
  obtain ⟨c, d⟩ := (show Int × Int from y)
  exact Prod.ext (Int.add_comm a c) (Int.add_comm b d)

theorem noiso : ¬ Nonempty (GrpIso GP GT) := by
  rintro ⟨e⟩
  exact nonab (comm_of_iso e (comm_of_iso isoTZ zz_comm) _ _)

theorem freeComm_ne : freeCommAB ≠ F2.one := by
  intro h
  have := congrArg Subtype.val h
  exact absurd this (by decide)

end OMA.X186w4C

theorem OMA.solution : type_of% @OMA.S_mo_279637.main :=
  ⟨OMA.X186w4C.F2, OMA.X186w4C.GW, OMA.X186w4C.GP, OMA.X186w4C.GT, OMA.X186w4C.F2_spec,
    OMA.X186w4C.loopGrp_spec OMA.X186w4C.hypW, OMA.X186w4C.loopGrp_spec OMA.X186w4C.hypP,
    OMA.X186w4C.loopGrp_spec OMA.X186w4C.hypT,
    ⟨OMA.X186w4C.iotaA, OMA.X186w4C.iotaB, zpow_one _, zpow_one _, OMA.X186w4C.F2_free⟩,
    ⟨OMA.X186w4C.isoPW⟩,
    ⟨OMA.X186w4C.isoPF, rfl, rfl, rfl, OMA.X186w4C.freeComm_ne⟩,
    OMA.X186w4C.nonab, ⟨OMA.X186w4C.isoTZ⟩, OMA.X186w4C.noiso⟩
