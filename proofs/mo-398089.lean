import OMAStatements.S_mo_398089
import Mathlib.Logic.Relation

open OMA.S_mo_398089

namespace OMA.P_mo_398089

variable {C : SmallCat} (E : InternalEquivRel C)

lemma end0 {Z : C.Obj} (u v : C.Hom Z E.R)
    (h : C.comp u E.d1 = C.comp v E.d0) :
    C.comp (C.comp (E.pb.lift u v h) E.m) E.d0 = C.comp u E.d0 := by
  rw [C.comp_assoc, E.trans_d0, ← C.comp_assoc, E.pb.lift_fst]

lemma end1 {Z : C.Obj} (u v : C.Hom Z E.R)
    (h : C.comp u E.d1 = C.comp v E.d0) :
    C.comp (C.comp (E.pb.lift u v h) E.m) E.d1 = C.comp v E.d1 := by
  rw [C.comp_assoc, E.trans_d1, ← C.comp_assoc, E.pb.lift_snd]

def toGroupoid : InternalGroupoid C where
  X := E.X
  R := E.R
  d0 := E.d0
  d1 := E.d1
  n := E.n
  tau := E.tau
  pb := E.pb
  m := E.m
  g2_d0 := E.refl_d0
  g2_d1 := E.refl_d1
  g3_d0 := E.trans_d0
  g3_d1 := E.trans_d1
  g4_left h := by
    apply E.mono
    · rw [end0, C.comp_assoc, E.refl_d0, C.comp_id, C.id_comp]
    · rw [end1]
  g4_right h := by
    apply E.mono
    · rw [end0]
    · rw [end1, C.comp_assoc, E.refl_d1, C.comp_id, C.id_comp]
  g5_assoc u v w huv hvw hl hr := by
    apply E.mono
    · rw [end0, end0, end0]
    · rw [end1, end1, end1]
  g6_d0 := E.symm_d0
  g6_d1 := E.symm_d1
  g7_right h := by
    apply E.mono
    · rw [end0, C.id_comp, C.comp_assoc, E.refl_d0, C.comp_id]
    · rw [end1, E.symm_d1, C.comp_assoc, E.refl_d1, C.comp_id]
  g7_left h := by
    apply E.mono
    · rw [end0, E.symm_d0, C.comp_assoc, E.refl_d0, C.comp_id]
    · rw [end1, C.id_comp, C.comp_assoc, E.refl_d1, C.comp_id]

def rel (E : InternalEquivRel setCat) (a b : E.X) : Prop :=
  ∃ r : E.R, E.d0 r = a ∧ E.d1 r = b

lemma rel_equiv (E : InternalEquivRel setCat) : Equivalence (rel E) := by
  constructor
  · intro a
    exact ⟨E.n a, congrFun E.refl_d0 a, congrFun E.refl_d1 a⟩
  · rintro a b ⟨r, hr0, hr1⟩
    exact ⟨E.tau r, (congrFun E.symm_d0 r).trans hr1,
      (congrFun E.symm_d1 r).trans hr0⟩
  · rintro a b c ⟨r, hr0, hr1⟩ ⟨s, hs0, hs1⟩
    let u : setCat.Hom Unit E.R := fun _ => r
    let v : setCat.Hom Unit E.R := fun _ => s
    have huv : setCat.comp u E.d1 = setCat.comp v E.d0 := by
      funext z
      exact hr1.trans hs0.symm
    let q := E.pb.lift u v huv ()
    refine ⟨E.m q, ?_, ?_⟩
    · have hh := congrFun (end0 E u v huv) ()
      exact hh.trans hr0
    · have hh := congrFun (end1 E u v huv) ()
      exact hh.trans hs1

end OMA.P_mo_398089

open OMA.P_mo_398089

theorem OMA.solution : type_of% @OMA.S_mo_398089.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C E
    exact ⟨toGroupoid E, rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  · intro C E Z a u h0 h1
    apply E.mono
    · rw [h0, C.comp_assoc, E.refl_d0, C.comp_id]
    · rw [h1, C.comp_assoc, E.refl_d1, C.comp_id]
  · intro E
    constructor
    · intro r s h
      let u : setCat.Hom Unit E.R := fun _ => r
      let v : setCat.Hom Unit E.R := fun _ => s
      have h0 : setCat.comp u E.d0 = setCat.comp v E.d0 := by
        funext z
        exact congrArg (fun p : setKernelPair E => p.val.1) h
      have h1 : setCat.comp u E.d1 = setCat.comp v E.d1 := by
        funext z
        exact congrArg (fun p : setKernelPair E => p.val.2) h
      exact congrFun (E.mono u v h0 h1) ()
    · rintro ⟨⟨a, b⟩, h⟩
      have h' : Quot.mk (rel E) a = Quot.mk (rel E) b := h
      obtain ⟨r, hr0, hr1⟩ := (rel_equiv E).eqvGen_iff.mp (Quot.eqvGen_exact h')
      refine ⟨r, Subtype.ext ?_⟩
      exact Prod.ext hr0 hr1
  · exact mod2EquivRel.mono
  · intro h
    let u : setCat.Hom Unit bz2InternalGroupoid.R := fun _ => true
    let v : setCat.Hom Unit bz2InternalGroupoid.R := fun _ => false
    have he : u = v := h u v rfl rfl
    exact Bool.noConfusion (congrFun he ())
