import OMAStatements.S_mo_463705
import Mathlib

open OMA.S_mo_463705

namespace OMA.P_mo_463705

lemma negzero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rwa [A.add_zero] at h

lemma subself (A : AbGroup) (x : A.Carrier) : abSub A x x = A.zero := by
  unfold abSub
  rw [A.add_comm, A.add_left_neg]

lemma bijq {C D : ChainComplex} (f : ChainMap C D)
    (h : ∀ n, Function.Bijective (f.f n).toFun) : IsQuasiIso f := by
  refine ⟨?_, ?_, ?_⟩
  · intro x ⟨u, hu⟩
    obtain ⟨v, rfl⟩ := (h 1).2 u
    exact ⟨v, (h 0).1 ((f.comm 0 v).symm.trans hu)⟩
  · intro y
    obtain ⟨x, rfl⟩ := (h 0).2 y
    exact ⟨x, (D.obj 1).zero, ((D.d 0).map_zero).trans (subself _ _).symm⟩
  · intro n
    constructor
    · intro x _ ⟨u, hu⟩
      obtain ⟨v, rfl⟩ := (h (n+2)).2 u
      exact ⟨v, (h (n+1)).1 ((f.comm (n+1) v).symm.trans hu)⟩
    · intro y hy
      obtain ⟨x, rfl⟩ := (h (n+1)).2 y
      refine ⟨x, (D.obj (n+2)).zero, ?_, ((D.d (n+1)).map_zero).trans (subself _ _).symm⟩
      exact (h n).1 ((f.comm n x).symm.trans (hy.trans (f.f n).map_zero.symm))

def zeroMap (A B : ChainComplex) : ChainMap A B where
  f := fun _ => zeroAbHom _ _
  comm := fun n x => (B.d n).map_zero

def shiftPlus (A : ChainComplex) (v : Nat) : ChainComplex where
  obj := fun n => match n with | 0 => finFreeAb v | k+1 => A.obj k
  d := fun _ => zeroAbHom _ _
  d_sq := fun _ _ => rfl

def cone (A : ChainComplex) (v : Nat) :=
  homotopyPushout (zeroMap A (freeComplex v)) (zeroMap A (freeComplex 0))

def fstHom (A B : AbGroup) : AbHom (abProd A B) A :=
  ⟨Prod.fst, fun _ _ => rfl, rfl, fun _ => rfl⟩

def sndHom (A B : AbGroup) : AbHom (abProd A B) B :=
  ⟨Prod.snd, fun _ _ => rfl, rfl, fun _ => rfl⟩

def coneMap (A : ChainComplex) (v : Nat)
    (hz : ∀ n x, (A.d n).toFun x = (A.obj n).zero) :
    ChainMap (cone A v) (shiftPlus A v) where
  f := fun n => match n with
    | 0 => fstHom _ _
    | _+1 => sndHom _ _
  comm := by
    intro n x
    cases n with
    | zero =>
      change (finFreeAb v).zero = (finFreeAb v).add (finFreeAb v).zero (finFreeAb v).zero
      rw [(finFreeAb v).zero_add]
    | succ n =>
      change (A.obj n).zero = (A.obj n).neg ((A.d n).toFun x.2)
      rw [hz, negzero]

lemma fin0eq (a b : (finFreeAb 0).Carrier) : a = b := by
  funext j
  exact Fin.elim0 j

lemma shiftClosed (A : ChainComplex) (v : Nat) (h : InPushoutClosure A)
    (hz : ∀ n x, (A.d n).toFun x = (A.obj n).zero) :
    InPushoutClosure (shiftPlus A v) := by
  apply InPushoutClosure.qiso (coneMap A v hz)
  · exact InPushoutClosure.pushout _ _ h (.free v) (.free 0)
  · apply bijq
    intro n
    cases n with
    | zero =>
      refine ⟨?_, fun y => ⟨(y, (finFreeAb 0).zero), rfl⟩⟩
      intro a b hab
      exact Prod.ext hab (fin0eq _ _)
    | succ n =>
      refine ⟨?_, fun y => ⟨(((finFreeAb 0).zero, (finFreeAb 0).zero), y), rfl⟩⟩
      intro a b hab
      exact Prod.ext (Prod.ext (fin0eq _ _) (fin0eq _ _)) hab

def identHom (A : AbGroup) : AbHom A A := ⟨id, fun _ _ => rfl, rfl, fun _ => rfl⟩

def sphere1Map : ChainMap (shiftPlus (freeComplex 1) 1) sphere1Complex where
  f := fun n => match n with | 0 => identHom _ | 1 => identHom _ | _+2 => identHom _
  comm := fun n x => by cases n with | zero => rfl | succ n => cases n <;> rfl

def sphere2Map : ChainMap (shiftPlus (shiftPlus (freeComplex 1) 0) 1) sphere2Complex where
  f := fun n => match n with | 0 => identHom _ | 1 => identHom _ | 2 => identHom _ | _+3 => identHom _
  comm := fun n x => by
    cases n with
    | zero => rfl
    | succ n => cases n with
      | zero => rfl
      | succ n => cases n <;> rfl

def loopMap : ChainMap (coequalizerComplex 1 1 id id) sphere1Complex where
  f := fun n => match n with | 0 => identHom _ | 1 => identHom _ | _+2 => identHom _
  comm := fun n x => by
    cases n with
    | zero =>
      change (fun _ : Fin 1 => (0 : Int)) = fun u => intFinSum (fun j : Fin 1 => (if j = u then x j else 0) - (if j = u then x j else 0))
      funext u
      simp [intFinSum]
    | succ n => cases n <;> rfl

lemma vanish (v e : Nat) (s t : Fin e → Fin v) (X : ChainComplex)
    (phi : ChainMap (coequalizerComplex v e s t) X) (h : IsQuasiIso phi)
    (k : Nat) (y : (X.obj (k+2)).Carrier)
    (hy : (X.d (k+1)).toFun y = (X.obj (k+1)).zero) :
    ∃ u : (X.obj (k+3)).Carrier, (X.d (k+2)).toFun u = y := by
  obtain ⟨x,u,_,hu⟩ := (h.2.2 (k+1)).2 y hy
  have hx : x = ((coequalizerComplex v e s t).obj (k+2)).zero := fin0eq _ _
  rw [hx, (phi.f (k+2)).map_zero, abSub, negzero, (X.obj (k+2)).add_zero] at hu
  exact ⟨u,hu⟩

lemma nonsphere (u : (sphere2Complex.obj 3).Carrier) :
    (sphere2Complex.d 2).toFun u ≠ (fun _ : Fin 1 => (1 : Int)) := by
  intro h
  have hh := congrFun h (0 : Fin 1)
  change (0 : Int) = 1 at hh
  omega

end OMA.P_mo_463705

open OMA.P_mo_463705

theorem OMA.solution : type_of% @OMA.S_mo_463705.main := by
  refine ⟨vanish, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · apply InPushoutClosure.qiso sphere2Map
    · exact shiftClosed _ _ (shiftClosed _ _ (.free 1) (fun _ _ => rfl)) (fun _ _ => rfl)
    · apply bijq
      intro n
      cases n with
      | zero => exact Function.bijective_id
      | succ n => cases n with
        | zero => exact Function.bijective_id
        | succ n => cases n <;> exact Function.bijective_id
  · intro v e s t phi h
    obtain ⟨u,hu⟩ := vanish v e s t _ phi h 0 (fun _ => 1) rfl
    exact nonsphere u hu
  · intro v e s t psi h
    have he : (psi.f 2).toFun (fun _ => 1) = ((coequalizerComplex v e s t).obj 2).zero := fin0eq _ _
    obtain ⟨u,hu⟩ := (h.2.2 1).1 (fun _ => 1) rfl ⟨_, ((coequalizerComplex v e s t).d 2).map_zero.trans he.symm⟩
    exact nonsphere u hu
  · apply InPushoutClosure.qiso sphere1Map
    · exact shiftClosed _ _ (.free 1) (fun _ _ => rfl)
    · apply bijq
      intro n
      cases n with
      | zero => exact Function.bijective_id
      | succ n => cases n <;> exact Function.bijective_id
  · refine ⟨1,1,id,id,loopMap,bijq _ ?_⟩
    intro n
    cases n with
    | zero => exact Function.bijective_id
    | succ n => cases n <;> exact Function.bijective_id
