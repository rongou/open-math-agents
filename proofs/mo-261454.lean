import OMAStatements.S_mo_261454
import Mathlib

-- Problem: mo-261454
-- Upstream: https://mathoverflow.net/questions/261454
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_261454
open OMA.S_mo_261454

theorem mon_ext {A B : CommAddMon} {f g : MonHom A B}
    (h : ∀ a, f.toFun a = g.toFun a) : f = g := by
  cases f with
  | mk f f₀ f₁ =>
    cases g with
    | mk g g₀ g₁ =>
      have e : f = g := funext h
      subst g
      rfl

theorem gr_ext {R : CommRingData} {C : SymMonLinearCat R}
    {X Y : GrObj C} {f g : GrHom X Y}
    (h : ∀ a, f.gradeHom.toFun a = g.gradeHom.toFun a)
    (hh : ∀ a, f.hom a = Eq.ndrec (motive := fun b => C.Hom (X.obj a) (Y.obj b))
      (g.hom a) (h a).symm) : f = g := by
  cases f with
  | mk f fh =>
    cases g with
    | mk g gh =>
      have e : f = g := mon_ext h
      subst g
      have e' : fh = gh := funext hh
      subst gh
      rfl

theorem gr_congr {R : CommRingData} {C : SymMonLinearCat R}
    {X Y : GrObj C} {f g : GrHom X Y} (e : f = g)
    (a : X.grade.Carrier) (h : f.gradeHom.toFun a = g.gradeHom.toFun a) :
    f.hom a = Eq.ndrec (motive := fun b => C.Hom (X.obj a) (Y.obj b))
      (g.hom a) h.symm := by
  subst g
  rfl

theorem cart {R : CommRingData} {C : SymMonLinearCat R}
    (A : CommAddMon) (Y : GrObj C) (f : MonHom A Y.grade) :
    IsCartesian (pullbackGrLift Y f) := by
  intro Z v h e
  cases v with
  | mk vg vh =>
    change MonHom.comp f h = vg at e
    subst vg
    refine ⟨⟨h, vh⟩, rfl, ?_, ?_⟩
    · refine gr_ext (fun _ => rfl) ?_
      intro a
      exact C.id_comp (vh a)
    · intro w hw he
      cases w with
      | mk wg wh =>
        change wg = h at hw
        subst wg
        refine gr_ext (fun _ => rfl) ?_
        intro a
        have ha := gr_congr he a rfl
        change C.comp (C.id _) (wh a) = vh a at ha
        rw [C.id_comp] at ha
        exact ha

def ofAlg {R : CommRingData} {C : SymMonLinearCat R}
    (X : GrObj C) (a : GradedAlgebra X.grade X.obj) : GrMonoid X where
  mul := ⟨addMonHom X.grade, fun p => a.gamma p.1 p.2⟩
  unit := ⟨zeroMonHom X.grade, fun _ => a.eta⟩
  mul_grade := rfl
  unit_grade := rfl
  mul_assoc := by
    refine gr_ext (fun p => X.grade.add_assoc p.1.1 p.1.2 p.2) ?_
    intro p
    exact a.assoc p.1.1 p.1.2 p.2
  left_unit := by
    refine gr_ext (fun p => X.grade.zero_add p.2) ?_
    intro p
    exact a.left_unit p.2
  right_unit := by
    refine gr_ext (fun p => (X.grade.add_comm p.1 X.grade.zero).trans (X.grade.zero_add p.1)) ?_
    intro p
    exact a.right_unit p.1

def toAlg {R : CommRingData} {C : SymMonLinearCat R}
    (X : GrObj C) (m : GrMonoid X) : GradedAlgebra X.grade X.obj := by
  rcases m with ⟨⟨mg, mh⟩, ⟨ug, uh⟩, em, eu, ha, hl, hr⟩
  change mg = addMonHom X.grade at em
  change ug = zeroMonHom X.grade at eu
  subst mg
  subst ug
  refine ⟨fun a b => mh (a,b), uh PUnit.unit, ?_, ?_, ?_⟩
  · intro a b c
    exact gr_congr ha ((a,b),c) (X.grade.add_assoc a b c)
  · intro a
    exact gr_congr hl (PUnit.unit,a) (X.grade.zero_add a)
  · intro a
    exact gr_congr hr (a,PUnit.unit) ((X.grade.add_comm a X.grade.zero).trans (X.grade.zero_add a))

theorem inverse₁ {R : CommRingData} {C : SymMonLinearCat R}
    (X : GrObj C) (m : GrMonoid X) : ofAlg X (toAlg X m) = m := by
  rcases m with ⟨⟨mg, mh⟩, ⟨ug, uh⟩, em, eu, ha, hl, hr⟩
  change mg = addMonHom X.grade at em
  change ug = zeroMonHom X.grade at eu
  subst mg
  subst ug
  have h : (fun _ : unitMon.Carrier => uh PUnit.unit) = uh := by
    funext p
    cases p
    rfl
  simp only [toAlg, ofAlg]
  congr

theorem inverse₂ {R : CommRingData} {C : SymMonLinearCat R}
    (X : GrObj C) (a : GradedAlgebra X.grade X.obj) : toAlg X (ofAlg X a) = a := by
  cases a
  rfl

end OMA.Aux_mo_261454

namespace OMA.Aux_mo_261454
open OMA.S_mo_261454

theorem unit_idem (R : CommRingData) (r : R.Carrier)
    (hu : IsUnitScalar R r) (h : r = R.mul r r) : r = R.one := by
  obtain ⟨v, hv⟩ := hu
  have hv' : R.mul v r = R.one := (R.mul_comm v r).trans hv
  calc
    r = R.mul R.one r := (R.one_mul r).symm
    _ = R.mul (R.mul v r) r := by rw [hv']
    _ = R.mul v (R.mul r r) := R.mul_assoc _ _ _
    _ = R.mul v r := congrArg (R.mul v) h.symm
    _ = R.one := hv'

theorem mul_shuffle (R : CommRingData) (a b c d : R.Carrier) :
    R.mul (R.mul a b) (R.mul c d) = R.mul (R.mul a c) (R.mul b d) := by
  rw [R.mul_assoc, ← R.mul_assoc b c d, R.mul_comm b c,
      R.mul_assoc c b d, ← R.mul_assoc]

theorem transport_smul {R : CommRingData} {C : SymMonLinearCat R}
    {ι : Type} (G : ι → C.Obj) {X : C.Obj} {i j : ι} (h : i = j)
    (r : R.Carrier) (f : C.Hom X (G i)) :
    Eq.ndrec (motive := fun k => C.Hom X (G k)) (C.smul r f) h =
      C.smul r (Eq.ndrec (motive := fun k => C.Hom X (G k)) f h) := by
  cases h
  rfl

theorem faithful_pair {R : CommRingData} {C : SymMonLinearCat R}
    {ι : Type} (G : ι → C.Obj) {X Y : C.Obj} {i j : ι} (h : j = i)
    (f : C.Hom X (G i)) (g : C.Hom Y (G j))
    (b : C.Hom X Y) (b' : C.Hom Y X) (r s : R.Carrier)
    (inv : C.comp b' b = C.id X)
    (hf : f = C.smul r (Eq.ndrec (motive := fun k => C.Hom X (G k)) (C.comp g b) h))
    (hg : g = C.smul s (Eq.ndrec (motive := fun k => C.Hom Y (G k)) (C.comp f b') h.symm))
    (faith : IsScalarFaithful C f) : R.mul r s = R.one := by
  cases h
  change f = C.smul r (C.comp g b) at hf
  change g = C.smul s (C.comp f b') at hg
  have he : f = C.smul (R.mul r s) f := by
    calc
      f = C.smul r (C.comp g b) := hf
      _ = C.smul r (C.comp (C.smul s (C.comp f b')) b) := by rw [hg]
      _ = C.smul (R.mul r s) f := by
        rw [C.smul_comp, C.comp_assoc, inv, C.comp_id, C.mul_smul]
  exact faith _ _ (by rw [← he, C.one_smul])

end OMA.Aux_mo_261454

open OMA.S_mo_261454 OMA.Aux_mo_261454 in
theorem OMA.solution : type_of% @OMA.S_mo_261454.main := by
  intro R C
  refine ⟨⟨cart, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro Y
    rfl
  · intro A B Y f g
    rfl
  · intro W X Y Z
    refine gr_ext (fun _ => rfl) ?_
    intro p
    exact C.pentagon (W.obj p.1.1.1) (X.obj p.1.1.2) (Y.obj p.1.2) (Z.obj p.2)
  · intro X Y
    refine gr_ext (fun _ => rfl) ?_
    intro p
    exact C.triangle (X.obj p.1.1) (Y.obj p.2)
  · intro X Y
    refine gr_ext (fun _ => rfl) ?_
    intro p
    exact C.braid_inv (X.obj p.1) (Y.obj p.2)
  · intro X Y Z
    refine gr_ext (fun _ => rfl) ?_
    intro p
    exact C.hexagon1 (X.obj p.1.1) (Y.obj p.1.2) (Z.obj p.2)
  · intro X
    exact ⟨toAlg X, ofAlg X, inverse₁ X, inverse₂ X⟩
  · constructor
    · intro X Y Z r1 r2 s1 s2 u1 v1 w1 u2 v2 w2 h1 h2 h3 h4
      unfold ScalarTwoCell at *
      have e1 : u1 = C.smul (R.mul r1 s1) w1 := by rw [h1, h2, C.mul_smul]
      have e2 : u2 = C.smul (R.mul r2 s2) w2 := by rw [h3, h4, C.mul_smul]
      have ec : C.comp u1 u2 =
          C.smul (R.mul (R.mul r1 s1) (R.mul r2 s2)) (C.comp w1 w2) := by
        simp only [e1, e2, C.smul_comp, C.comp_smul, ← C.mul_smul]
      exact ⟨e1, (mul_shuffle R r1 r2 s1 s2).symm ▸ ec, ec⟩
    · intro A G cf
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro a
        constructor
        · apply unit_idem R _ (cf.isUnit a A.zero)
          simpa only [A.zero_add] using cf.add_right a A.zero A.zero
        · apply unit_idem R _ (cf.isUnit A.zero a)
          simpa only [A.zero_add] using cf.add_left A.zero A.zero a
      · intro a b c
        simp only [twistedBraid, cf.add_right, C.smul_comp, C.comp_smul,
          C.smul_tensorHom, C.tensorHom_smul, ← C.mul_smul]
        rw [R.mul_comm (cf.eps a c) (cf.eps a b), C.hexagon1]
      · intro a b c
        simp only [twistedBraid, cf.add_left, C.smul_comp, C.comp_smul,
          C.smul_tensorHom, C.tensorHom_smul, ← C.mul_smul]
        rw [C.hexagon2]
      · intro a b
        simp only [twistedBraid, C.smul_comp, C.comp_smul, ← C.mul_smul, C.braid_inv]
      · intro alg
        constructor
        · unfold IsEpsCommutative ScalarTwoCell
          simp only [twistedBraid, C.comp_smul, transport_smul]
        · intro he a b faith
          exact faithful_pair G (A.add_comm b a) (alg.gamma a b) (alg.gamma b a)
            (C.braid (G a) (G b)) (C.braid (G b) (G a)) (cf.eps a b) (cf.eps b a)
            (C.braid_inv _ _) (he a b) (he b a) faith
