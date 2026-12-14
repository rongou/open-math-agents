import OMAStatements.S_mo_316087
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

open OMA.S_mo_316087
namespace OMA.P_mo_316087

abbrev ag {R : CRing} (A : AInfAlg R) : AddCommGroup A.Carrier :=
  letI : Add A.Carrier := ⟨A.add⟩
  letI : Neg A.Carrier := ⟨A.neg⟩
  letI : Zero A.Carrier := ⟨A.zero⟩
  letI := AddGroup.ofLeftAxioms A.add_assoc A.zero_add A.add_left_neg
  { add_comm := A.add_comm }

lemma dup {R : CRing} (A : AInfAlg R) (x : A.Carrier) (h : x = A.add x x) : x = A.zero := by
  letI := ag A
  change x = x + x at h
  change x = 0
  exact add_left_cancel (show x + x = x + 0 by rw [← h, add_zero])

lemma sz {R : CRing} (A : AInfAlg R) (r : R.Carrier) : A.smul r A.zero = A.zero :=
  dup A _ (by simpa only [A.zero_add] using A.smul_add r A.zero A.zero)

lemma zs {R : CRing} (A : AInfAlg R) (x : A.Carrier) : A.smul R.zero x = A.zero :=
  dup A _ (by simpa only [R.zero_add] using A.add_smul R.zero R.zero x)

lemma mzl {R : CRing} (A : AInfAlg R) (x : A.Carrier) : A.m2 A.zero x = A.zero :=
  dup A _ (by simpa only [A.zero_add] using A.m2_add_left A.zero A.zero x)

lemma mzr {R : CRing} (A : AInfAlg R) (x : A.Carrier) : A.m2 x A.zero = A.zero :=
  dup A _ (by simpa only [A.zero_add] using A.m2_add_right x A.zero A.zero)

lemma tz1 {R : CRing} (A : AInfAlg R) (x y : A.Carrier) : A.m3 A.zero x y = A.zero :=
  dup A _ (by simpa only [A.zero_add] using A.m3_add_1 A.zero A.zero x y)
lemma tz2 {R : CRing} (A : AInfAlg R) (x y : A.Carrier) : A.m3 x A.zero y = A.zero :=
  dup A _ (by simpa only [A.zero_add] using A.m3_add_2 x A.zero A.zero y)
lemma tz3 {R : CRing} (A : AInfAlg R) (x y : A.Carrier) : A.m3 x y A.zero = A.zero :=
  dup A _ (by simpa only [A.zero_add] using A.m3_add_3 x y A.zero A.zero)

variable {R : CRing} (A : AInfAlg R) (B : AugStrictUnitalAInf R)
variable (g : AInfHom A (augIdealAInf B))

abbrev v (a : A.Carrier) : B.Carrier := (g.toFun a).1

lemma va (a b : A.Carrier) : v A B g (A.add a b) = B.add (v A B g a) (v A B g b) := congrArg Subtype.val (g.map_add a b)
lemma vs (r : R.Carrier) (a : A.Carrier) : v A B g (A.smul r a) = B.smul r (v A B g a) := congrArg Subtype.val (g.map_smul r a)
lemma v1 (a : A.Carrier) : v A B g (A.m1 a) = B.m1 (v A B g a) := congrArg Subtype.val (g.map_m1 a)
lemma v2 (a b : A.Carrier) : v A B g (A.m2 a b) = B.m2 (v A B g a) (v A B g b) := congrArg Subtype.val (g.map_m2 a b)
lemma v3 (a b c : A.Carrier) : v A B g (A.m3 a b c) = B.m3 (v A B g a) (v A B g b) (v A B g c) := congrArg Subtype.val (g.map_m3 a b c)
lemma vz : v A B g A.zero = B.zero := dup B.toAInfAlg _ (by simpa only [A.zero_add] using va A B g A.zero A.zero)

abbrev extn : AugStrictUnitalAInfHom (unitalize A) B where
  toFun := fun p => B.add (B.smul p.1 B.unit) (v A B g p.2)
  map_add := by
    intro a b
    change B.add (B.smul (R.add a.1 b.1) B.unit) (v A B g (A.add a.2 b.2)) = _
    rw [B.add_smul, va]
    letI := ag B.toAInfAlg
    change (B.smul a.1 B.unit + B.smul b.1 B.unit) + (v A B g a.2 + v A B g b.2) =
      (B.smul a.1 B.unit + v A B g a.2) + (B.smul b.1 B.unit + v A B g b.2)
    abel
  map_smul := by
    intro r a
    change B.add (B.smul (R.mul r a.1) B.unit) (v A B g (A.smul r a.2)) = _
    rw [B.mul_smul, vs, B.smul_add]
  map_m1 := by
    intro a
    change B.add (B.smul R.zero B.unit) (v A B g (A.m1 a.2)) = _
    rw [zs B.toAInfAlg, B.zero_add, v1, B.m1_add, B.m1_smul, B.m1_unit, sz B.toAInfAlg, B.zero_add]
  map_m2 := by
    intro a b
    change B.add (B.smul (R.mul a.1 b.1) B.unit) (v A B g (A.add (A.add (A.smul a.1 b.2) (A.smul b.1 a.2)) (A.m2 a.2 b.2))) = _
    simp only [va, vs, v2, B.m2_add_left, B.m2_add_right, B.m2_smul_left, B.m2_smul_right, B.m2_unit_left, B.m2_unit_right, B.mul_smul]
    simp only [B.add_assoc]
  map_m3 := by
    intro a b c
    change B.add (B.smul R.zero B.unit) (v A B g (A.m3 a.2 b.2 c.2)) = _
    simp only [zs B.toAInfAlg, B.zero_add, v3, B.m3_add_1, B.m3_add_2, B.m3_add_3, B.m3_smul_1, B.m3_smul_2, B.m3_smul_3, B.m3_unit_1, B.m3_unit_2, B.m3_unit_3, sz B.toAInfAlg]
  map_unit := by
    change B.add (B.smul R.one B.unit) (v A B g A.zero) = _
    rw [B.one_smul, vz, B.add_zero]
  map_eps := by
    intro a
    change B.eps (B.add (B.smul a.1 B.unit) (v A B g a.2)) = a.1
    rw [B.eps_add, B.eps_smul, B.eps_unit, R.mul_one, (g.toFun a.2).2, R.add_zero]

lemma splitp (p : R.Carrier × A.Carrier) :
    p = (unitalize A).add ((unitalize A).smul p.1 (unitalize A).unit) (R.zero, p.2) := by
  apply Prod.ext
  · change p.1 = R.add (R.mul p.1 R.one) R.zero
    rw [R.mul_one, R.add_zero]
  · change p.2 = A.add (A.smul p.1 A.zero) p.2
    rw [sz, A.zero_add]

lemma homExt {C D : AInfAlg R} (f g : AInfHom C D) (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

lemma augExt {C D : AugStrictUnitalAInf R} (f g : AugStrictUnitalAInfHom C D) (h : f.toFun = g.toFun) : f = g := by
  have hh : f.toAInfHom = g.toAInfHom := homExt _ _ h
  cases f
  cases g
  cases hh
  rfl

lemma vanishNeg (F : A.Carrier → A.Carrier) (hadd : ∀ x y, F (A.add x y) = A.add (F x) (F y))
    (x : A.Carrier) (hz : F x = A.zero) : F (A.neg x) = A.zero := by
  have hh := hadd (A.neg x) x
  have h0 : F A.zero = A.zero := dup A _ (by simpa only [A.zero_add] using hadd A.zero A.zero)
  rw [A.add_left_neg, h0, hz, A.add_zero] at hh
  exact hh.symm

end OMA.P_mo_316087

open OMA.P_mo_316087

theorem OMA.solution : type_of% @OMA.S_mo_316087.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R A e1 e2 h1 h2
    exact (h2.2 e1).symm.trans (h1.1 e2)
  · intro R A e h
    apply dup A
    simpa only [h.1, h.2] using A.stasheff2 e e
  · intro R A e h
    have hh := A.stasheff4 e e e e
    simp only [h.1, h.2, RMod.sub] at hh
    rw [A.add_comm (A.m3 e e e) (A.neg (A.m3 e e e)), A.add_left_neg, A.zero_add] at hh
    exact dup A _ hh.symm
  · intro R A e h hl hr
    refine ⟨?_, ?_, ?_⟩
    · intro a b
      have hh := A.stasheff4 e e a b
      simp only [hl, h.1, h.2, mzl, A.zero_add, RMod.sub, A.add_zero] at hh
      rwa [A.add_comm (A.m3 e a b) (A.neg (A.m3 e a b)), A.add_left_neg] at hh
    · intro a b
      have hh := A.stasheff4 a e e b
      simp only [hl, hr, h.1, h.2, mzl, mzr, A.zero_add, RMod.sub] at hh
      rw [A.add_comm (A.m3 a e b) (A.neg (A.m3 a e b)), A.add_left_neg, A.zero_add] at hh
      exact hh.symm
    · intro a b
      have hh := A.stasheff4 a b e e
      simp only [hr, h.1, h.2, mzr, A.add_zero, RMod.sub] at hh
      rwa [A.zero_add, A.add_left_neg] at hh
  · intro R A B
    refine ⟨⟨restrictToIdeal A B, extn A B, ?_, ?_⟩, fun _ => rfl⟩
    · intro f
      apply augExt
      funext p
      change B.add (B.smul p.1 B.unit) (f.toFun (R.zero, p.2)) = f.toFun p
      conv_rhs => rw [splitp A p]
      rw [f.map_add, f.map_smul, f.map_unit]
    · intro g
      apply homExt
      funext a
      apply Subtype.ext
      change B.add (B.smul R.zero B.unit) (v A B g a) = v A B g a
      rw [zs B.toAInfAlg, B.zero_add]
  · intro R A e eps he
    have hp : redProj A e eps e = A.zero := by
      unfold redProj RMod.sub
      rw [he, A.one_smul, A.add_comm, A.add_left_neg]
    constructor
    · intro hh
      exact ⟨fun a b => by rw [← hh, hp, tz1], fun a b => by rw [← hh, hp, tz2], fun a b => by rw [← hh, hp, tz3]⟩
    · intro ⟨h1,h2,h3⟩ a b c
      have k1 (x y z : A.Carrier) : A.m3 (redProj A e eps x) y z = A.m3 x y z := by
        unfold redProj RMod.sub
        rw [A.m3_add_1, vanishNeg A (fun t => A.m3 t y z) (fun u v => A.m3_add_1 u v y z) _ (by rw [A.m3_smul_1, h1, sz]), A.add_zero]
      have k2 (x y z : A.Carrier) : A.m3 x (redProj A e eps y) z = A.m3 x y z := by
        unfold redProj RMod.sub
        rw [A.m3_add_2, vanishNeg A (fun t => A.m3 x t z) (fun u v => A.m3_add_2 x u v z) _ (by rw [A.m3_smul_2, h2, sz]), A.add_zero]
      have k3 (x y z : A.Carrier) : A.m3 x y (redProj A e eps z) = A.m3 x y z := by
        unfold redProj RMod.sub
        rw [A.m3_add_3, vanishNeg A (fun t => A.m3 x y t) (fun u v => A.m3_add_3 x y u v) _ (by rw [A.m3_smul_3, h3, sz]), A.add_zero]
      rw [k1, k2, k3]
  · refine ⟨⟨by decide, ⟨(unitalize nonTrivialAInf).m3_unit_1, (unitalize nonTrivialAInf).m3_unit_2, (unitalize nonTrivialAInf).m3_unit_3⟩⟩, ?_⟩
    intro h
    have := h 1 1 1 1
    norm_num at this
