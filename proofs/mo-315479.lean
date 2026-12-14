import OMAStatements.S_mo_315479
import Mathlib

-- Problem: mo-315479
-- Upstream: https://mathoverflow.net/questions/315479
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_315479

open OMA.S_mo_315479

universe v

variable {C D : PreaddCat.{v}}

theorem add_cancel_left {X Y : C.Obj} (a b c : C.Hom X Y)
    (h : C.add a b = C.add a c) : b = c := by
  have t := congrArg (C.add (C.neg a)) h
  simpa only [← C.add_assoc, C.neg_add_cancel, C.zero_add] using t

theorem add_zero {X Y : C.Obj} (a : C.Hom X Y) :
    C.add a (C.zero X Y) = a := by
  rw [C.add_comm, C.zero_add]

theorem eq_zero_of_idem {X Y : C.Obj} (a : C.Hom X Y)
    (h : C.add a a = a) : a = C.zero X Y := by
  apply add_cancel_left a
  rw [h, add_zero]

theorem comp_zero {X Y Z : C.Obj} (a : C.Hom X Y) :
    C.comp a (C.zero Y Z) = C.zero X Z := by
  apply eq_zero_of_idem
  rw [← C.comp_add, C.zero_add]

theorem zero_comp {X Y Z : C.Obj} (a : C.Hom Y Z) :
    C.comp (C.zero X Y) a = C.zero X Z := by
  apply eq_zero_of_idem
  rw [← C.add_comp, C.zero_add]

theorem map_zero (F : AddFunctor C D) (X Y : C.Obj) :
    F.map (C.zero X Y) = D.zero (F.obj X) (F.obj Y) := by
  apply eq_zero_of_idem
  rw [← F.map_add, C.zero_add]

theorem comp_neg {X Y Z : C.Obj} (a : C.Hom X Y) (b : C.Hom Y Z) :
    C.comp a (C.neg b) = C.neg (C.comp a b) := by
  have t : C.add (C.comp a b) (C.comp a (C.neg b)) =
      C.add (C.comp a b) (C.neg (C.comp a b)) := by
    rw [C.add_comm (C.comp a b), ← C.comp_add, C.neg_add_cancel, comp_zero,
      C.add_comm (C.comp a b), C.neg_add_cancel]
  exact add_cancel_left _ _ _ t

theorem eq_of_neg_add_eq_zero {X Y : C.Obj} {a b : C.Hom X Y}
    (h : C.add (C.neg a) b = C.zero X Y) : a = b := by
  apply add_cancel_left (C.neg a)
  rw [C.neg_add_cancel, h]

theorem adj_hom_left {L : AddFunctor C D} {R : AddFunctor D C}
    (A : Adjunction L R) {X : C.Obj} {Y : D.Obj}
    (h : D.Hom (L.obj X) Y) :
    D.comp (L.map (C.comp (A.unit X) (R.map h))) (A.counit Y) = h := by
  rw [L.map_comp, D.comp_assoc, A.counit_nat, ← D.comp_assoc, A.left_tri, D.id_comp]

theorem adj_hom_right {L : AddFunctor C D} {R : AddFunctor D C}
    (A : Adjunction L R) {X : C.Obj} {Y : D.Obj}
    (h : C.Hom X (R.obj Y)) :
    C.comp (A.unit X) (R.map (D.comp (L.map h) (A.counit Y))) = h := by
  rw [R.map_comp, ← C.comp_assoc, ← A.unit_nat, C.comp_assoc, A.right_tri, C.comp_id]

theorem vanishing_left {L : AddFunctor C D} {R : AddFunctor D C}
    (A : Adjunction L R) {X : C.Obj} {Y : D.Obj}
    (H : ∀ h : C.Hom X (R.obj Y), h = C.zero X (R.obj Y))
    (h : D.Hom (L.obj X) Y) : h = D.zero (L.obj X) Y := by
  rw [← adj_hom_left A h, H (C.comp (A.unit X) (R.map h)), map_zero, zero_comp]

theorem vanishing_right {L : AddFunctor C D} {R : AddFunctor D C}
    (A : Adjunction L R) {X : C.Obj} {Y : D.Obj}
    (H : ∀ h : D.Hom (L.obj X) Y, h = D.zero (L.obj X) Y)
    (h : C.Hom X (R.obj Y)) : h = C.zero X (R.obj Y) := by
  rw [← adj_hom_right A h, H (D.comp (L.map h) (A.counit Y)), map_zero, comp_zero]

theorem vanishing_iso {X Y Y' : C.Obj} (e : Iso Y Y')
    (H : ∀ h : C.Hom X Y', h = C.zero X Y')
    (h : C.Hom X Y) : h = C.zero X Y := by
  have t := congrArg (fun k => C.comp k e.inv) (H (C.comp h e.hom))
  rwa [C.comp_assoc, e.hom_inv, C.comp_id, zero_comp] at t

theorem precomp_inj (T : TriangulatedData C) {X Y Z : C.Obj}
    {a : C.Hom X Y} {b : C.Hom Y Z} {c : C.Hom Z (T.shift.obj X)}
    (dist : T.DistTriangle a b c) {G : C.Obj}
    (H : ∀ h : C.Hom Z G, h = C.zero Z G)
    (h k : C.Hom Y G) (eq : C.comp a h = C.comp a k) : h = k := by
  have hz : C.comp a (C.add (C.neg h) k) = C.zero X G := by
    rw [C.comp_add, comp_neg, eq, C.neg_add_cancel]
  obtain ⟨l, hl⟩ := (T.hom_exact_mid dist G _).mp hz
  rw [H l, comp_zero] at hl
  exact eq_of_neg_add_eq_zero hl.symm

theorem precomp_surj (T : TriangulatedData C) {X Y Z : C.Obj}
    {a : C.Hom X Y} {b : C.Hom Y Z} {c : C.Hom Z (T.shift.obj X)}
    (dist : T.DistTriangle a b c) {G : C.Obj}
    (H : ∀ h : C.Hom Z (T.shift.obj G), h = C.zero Z (T.shift.obj G))
    (k : C.Hom X G) : ∃ h : C.Hom Y G, C.comp a h = k := by
  apply (T.hom_exact_left dist G k).mpr
  exact H _

variable {E : ArrowDerivatorData.{v}} {B : BousfieldData E}

theorem local_shift {U G : E.C.Obj} (H : IsLocal B G) (hU : B.IsAcyclic U)
    (h : E.C.Hom U (E.triC.shift.obj G)) :
    h = E.C.zero U (E.triC.shift.obj G) :=
  vanishing_right E.triC.unshift_adj (H _ (B.acyclic_unshift _ hU)) h

theorem coh_vanish {f g : E.C2.Obj} (hf : IsFLoc B f) (hg : IsFLoc B g)
    (h : E.C2.Hom (E.lkan1.obj (E.cofib f)) g) :
    h = E.C2.zero (E.lkan1.obj (E.cofib f)) g :=
  vanishing_left E.adj1 (hg.2 _ hf.1) h

theorem coh_shift_vanish {f g : E.C2.Obj} (hf : IsFLoc B f) (hg : IsFLoc B g)
    (h : E.C2.Hom (E.lkan1.obj (E.cofib f)) (E.triC2.shift.obj g)) :
    h = E.C2.zero (E.lkan1.obj (E.cofib f)) (E.triC2.shift.obj g) :=
  vanishing_left E.adj1 (vanishing_iso (E.eval1_shift g) (local_shift hg.2 hf.1)) h

theorem source_bij {f g : E.C2.Obj} (hf : IsFLoc B f) (hg : IsFLoc B g) :
    IsBijective (fun φ : E.C2.Hom f g => E.eval0.map φ) := by
  constructor
  · intro h k hk
    change E.eval0.map h = E.eval0.map k at hk
    apply precomp_inj E.triC2 (E.coh_tri_dist f) (coh_vanish hf hg) h k
    rw [← E.adj0.counit_nat h, ← E.adj0.counit_nat k, hk]
  · intro k
    obtain ⟨h, he⟩ := precomp_surj E.triC2 (E.coh_tri_dist f)
      (coh_shift_vanish hf hg) (E.C2.comp (E.lkan0.map k) (E.adj0.counit g))
    refine ⟨h, ?_⟩
    rw [← E.adj0.counit_nat h] at he
    have t := congrArg (fun m => E.C.comp (E.adj0.unit (E.eval0.obj f)) (E.eval0.map m)) he
    simpa only [adj_hom_right] using t

theorem dia_bij {f g : E.C2.Obj} (hf : IsFLoc B f) (hg : IsFLoc B g) :
    IsBijective (fun φ : E.C2.Hom f g => diaMap E φ) := by
  have hs := source_bij hf hg
  constructor
  · intro h k eq
    exact hs.1 h k (congrArg ArrHom.src eq)
  · intro d
    obtain ⟨h, hh⟩ := hs.2 d.src
    change E.eval0.map h = d.src at hh
    have ht : E.eval1.map h = d.tgt := by
      apply precomp_inj E.triC (E.incoh_tri_dist f) (hg.2 _ hf.1)
      rw [E.diaMap_comm, hh, d.sq]
    refine ⟨h, ?_⟩
    cases d with
    | mk src tgt sq =>
      change ArrHom.mk (E.eval0.map h) (E.eval1.map h) _ = ArrHom.mk src tgt sq
      congr

end OMA.Aux_mo_315479

theorem OMA.solution : type_of% @OMA.S_mo_315479.main := by
  intro D B
  refine ⟨?_, ?_, ?_⟩
  · intro f g hf hg
    exact OMA.Aux_mo_315479.source_bij hf hg
  · intro f g hf hg
    exact OMA.Aux_mo_315479.dia_bij hf hg
  · intro X
    obtain ⟨f, h1, h2, h3⟩ := B.has_localization X
    exact ⟨f, ⟨h1, h2⟩, h3⟩
