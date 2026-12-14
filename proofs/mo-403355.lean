import OMAStatements.S_mo_403355
import Mathlib

namespace OMA.Mo403355Aux

open OMA.S_mo_403355

private instance (A : AbGroup) : AddCommGroup A.Carrier where
  zero := A.zero
  add := A.add
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  neg_add_cancel := A.neg_add_cancel
  add_comm := A.add_comm
  nsmul := @nsmulRec A.Carrier ⟨A.zero⟩ ⟨A.add⟩
  zsmul := @zsmulRec A.Carrier ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec A.Carrier ⟨A.zero⟩ ⟨A.add⟩)

private theorem cast_add (R : ZGradedRing) {i j : Int} (e : i = j)
    (x y : (R.part i).Carrier) :
    castPart R e (x + y) = castPart R e x + castPart R e y := by
  subst j
  rfl

private theorem cast_sigma (R : Tau1SLaxSymMonFunctor) {i j : Int} (e : i = j)
    (x : (R.toRing.part i).Carrier) :
    castPart R.toRing e ((R.sigma i).toFun x) =
      (R.sigma j).toFun (castPart R.toRing e x) := by
  subst j
  rfl

private theorem left_sigma (R : Tau1SLaxSymMonFunctor) (k : Int)
    (x : (R.toRing.part k).Carrier) :
    (R.sigma k).toFun x =
      castPart R.toRing (Int.zero_add k) (R.toRing.mul ((R.sigma 0).toFun R.toRing.one) x) := by
  rw [← R.sigma_mul_left, cast_sigma]
  exact congrArg (R.sigma k).toFun (R.toRing.one_mul x).symm

private theorem right_sigma (R : Tau1SLaxSymMonFunctor) (k : Int)
    (x : (R.toRing.part k).Carrier) :
    (R.sigma k).toFun x =
      castPart R.toRing (Int.add_zero k) (R.toRing.mul x ((R.sigma 0).toFun R.toRing.one)) := by
  rw [← R.sigma_mul_right, cast_sigma]
  exact congrArg (R.sigma k).toFun (R.toRing.mul_one x).symm

private def halfMap (R : ZGradedRing) (h : (R.part 0).Carrier) {k : Int}
    (x : (R.part k).Carrier) : (R.part k).Carrier :=
  castPart R (Int.zero_add k) (R.mul h x)

private theorem half_add (R : ZGradedRing) (h : (R.part 0).Carrier) {k : Int}
    (x y : (R.part k).Carrier) : halfMap R h (x + y) = halfMap R h x + halfMap R h y := by
  unfold halfMap
  rw [show R.mul h (x + y) = R.mul h x + R.mul h y from R.mul_add h x y, cast_add]

private theorem half_double (R : ZGradedRing) (h : (R.part 0).Carrier) (hh : h + h = R.one)
    {k : Int} (x : (R.part k).Carrier) : halfMap R h x + halfMap R h x = x := by
  unfold halfMap
  rw [← cast_add, ← show R.mul (h + h) x = R.mul h x + R.mul h x from R.add_mul h h x, hh]
  exact R.one_mul x

private theorem double_inj (R : ZGradedRing) (h : (R.part 0).Carrier) (hh : h + h = R.one)
    {k : Int} {x y : (R.part k).Carrier} (e : x + x = y + y) : x = y := by
  have he := congrArg (halfMap R h) e
  simpa only [half_add, half_double R h hh] using he

private def mkHom (A B : AbGroup) (f : A.Carrier → B.Carrier)
    (hf : ∀ x y, f (x + y) = f x + f y) : A.Carrier →+ B.Carrier where
  toFun := f
  map_add' := hf
  map_zero' := by
    have e := hf 0 0
    rw [zero_add] at e
    exact add_left_cancel (show f 0 + f 0 = f 0 + 0 by rw [add_zero]; exact e.symm)

private def sigmaHom (R : Tau1SLaxSymMonFunctor) (k : Int) :
    (R.toRing.part k).Carrier →+ (R.toRing.part k).Carrier :=
  mkHom _ _ (R.sigma k).toFun (R.sigma k).map_add

private def mulLeft (R : ZGradedRing) {k l : Int} (a : (R.part k).Carrier) :
    (R.part l).Carrier →+ (R.part (k + l)).Carrier :=
  mkHom _ _ (R.mul a) (R.mul_add a)

private def mulRight (R : ZGradedRing) {k l : Int} (b : (R.part l).Carrier) :
    (R.part k).Carrier →+ (R.part (k + l)).Carrier :=
  mkHom _ _ (fun a => R.mul a b) (fun x y => R.add_mul x y b)

private def proj (R : Tau1SLaxSymMonFunctor) (h : (R.toRing.part 0).Carrier) (s : Bool)
    {k : Int} (x : (R.toRing.part k).Carrier) : (R.toRing.part k).Carrier :=
  halfMap R.toRing h (if s then x - sigmaHom R k x else x + sigmaHom R k x)

private theorem proj_double (R : Tau1SLaxSymMonFunctor) (h : (R.toRing.part 0).Carrier)
    (hh : h + h = R.toRing.one) (s : Bool) {k : Int} (x : (R.toRing.part k).Carrier) :
    proj R h s x + proj R h s x =
      (if s then x - sigmaHom R k x else x + sigmaHom R k x) :=
  half_double R.toRing h hh _

private theorem proj_add (R : Tau1SLaxSymMonFunctor) (h : (R.toRing.part 0).Carrier)
    (s : Bool) {k : Int} (x y : (R.toRing.part k).Carrier) :
    proj R h s (x + y) = proj R h s x + proj R h s y := by
  change halfMap _ _ (if s then x + y - sigmaHom R k (x + y) else x + y + sigmaHom R k (x + y)) = _
  cases s <;> simp only [Bool.false_eq_true, if_false, if_true, map_add, proj] <;>
    rw [← half_add] <;> congr 1 <;> abel

private def projHom (R : Tau1SLaxSymMonFunctor) (h : (R.toRing.part 0).Carrier)
    (s : Bool) (k : Int) : (R.toRing.part k).Carrier →+ (R.toRing.part k).Carrier :=
  mkHom _ _ (proj R h s) (proj_add R h s)

private theorem proj_cast (R : Tau1SLaxSymMonFunctor) (h : (R.toRing.part 0).Carrier)
    (s : Bool) {i j : Int} (e : i = j) (x : (R.toRing.part i).Carrier) :
    proj R h s (castPart R.toRing e x) = castPart R.toRing e (proj R h s x) := by
  subst j
  rfl

private theorem proj_eigen (R : Tau1SLaxSymMonFunctor) (h : (R.toRing.part 0).Carrier)
    (hh : h + h = R.toRing.one) (s : Bool) {k : Int} (x : (R.toRing.part k).Carrier) :
    sigmaHom R k (proj R h s x) = if s then -proj R h s x else proj R h s x := by
  apply double_inj R.toRing h hh
  rw [← map_add, proj_double R h hh]
  have hi : sigmaHom R k (sigmaHom R k x) = x := R.sigma_invol k x
  cases s
  · simp only [Bool.false_eq_true, if_false, map_add, hi, proj_double R h hh]
    abel
  · simp only [if_true, map_sub, hi, ← neg_add, proj_double R h hh]
    abel

private theorem proj_fixed (R : Tau1SLaxSymMonFunctor) (h : (R.toRing.part 0).Carrier)
    (hh : h + h = R.toRing.one) (s : Bool) {k : Int} (x : (R.toRing.part k).Carrier) :
    proj R h s x = x ↔ sigmaHom R k x = if s then -x else x := by
  constructor
  · intro hx
    simpa only [hx] using proj_eigen R h hh s x
  · intro hx
    apply double_inj R.toRing h hh
    rw [proj_double R h hh]
    cases s <;> simp_all only [Bool.false_eq_true, if_false, if_true, sub_neg_eq_add]

private theorem proj_idem (R : Tau1SLaxSymMonFunctor) (h : (R.toRing.part 0).Carrier)
    (hh : h + h = R.toRing.one) (s : Bool) {k : Int} (x : (R.toRing.part k).Carrier) :
    proj R h s (proj R h s x) = proj R h s x :=
  (proj_fixed R h hh s _).2 (proj_eigen R h hh s x)

private theorem proj_sum (R : Tau1SLaxSymMonFunctor) (h : (R.toRing.part 0).Carrier)
    (hh : h + h = R.toRing.one) {k : Int} (x : (R.toRing.part k).Carrier) :
    proj R h false x + proj R h true x = x := by
  apply double_inj R.toRing h hh
  rw [show (proj R h false x + proj R h true x) + (proj R h false x + proj R h true x) =
    (proj R h false x + proj R h false x) + (proj R h true x + proj R h true x) by abel,
    proj_double R h hh, proj_double R h hh]
  simp only [Bool.false_eq_true, if_false, if_true]
  abel

private theorem proj_other (R : Tau1SLaxSymMonFunctor) (h : (R.toRing.part 0).Carrier)
    (hh : h + h = R.toRing.one) (s : Bool) {k : Int} (x : (R.toRing.part k).Carrier)
    (hx : proj R h s x = x) : proj R h (!s) x = 0 := by
  have he := proj_sum R h hh x
  cases s
  · exact add_left_cancel (show x + proj R h true x = x + 0 by simpa only [hx, add_zero] using he)
  · exact add_right_cancel (show proj R h false x + x = 0 + x by simpa only [hx, zero_add] using he)
private theorem proj_mul_right (R : Tau1SLaxSymMonFunctor) (h : (R.toRing.part 0).Carrier)
    (hh : h + h = R.toRing.one) (s : Bool) {k l : Int}
    (a : (R.toRing.part k).Carrier) (b : (R.toRing.part l).Carrier) :
    proj R h s (R.toRing.mul a b) = R.toRing.mul (proj R h s a) b := by
  let f := mulRight R.toRing (k := k) b
  apply double_inj R.toRing h hh
  change proj R h s (f a) + proj R h s (f a) = f (proj R h s a) + f (proj R h s a)
  rw [← map_add, proj_double R h hh, proj_double R h hh]
  have e : sigmaHom R (k + l) (f a) = f (sigmaHom R k a) := R.sigma_mul_left a b
  cases s <;> simp only [Bool.false_eq_true, if_false, if_true, map_add, map_sub, e]

private theorem proj_mul_left (R : Tau1SLaxSymMonFunctor) (h : (R.toRing.part 0).Carrier)
    (hh : h + h = R.toRing.one) (s : Bool) {k l : Int}
    (a : (R.toRing.part k).Carrier) (b : (R.toRing.part l).Carrier) :
    proj R h s (R.toRing.mul a b) = R.toRing.mul a (proj R h s b) := by
  let f := mulLeft R.toRing (l := l) a
  apply double_inj R.toRing h hh
  change proj R h s (f b) + proj R h s (f b) = f (proj R h s b) + f (proj R h s b)
  rw [← map_add, proj_double R h hh, proj_double R h hh]
  have e : sigmaHom R (k + l) (f b) = f (sigmaHom R l b) := R.sigma_mul_right a b
  cases s <;> simp only [Bool.false_eq_true, if_false, if_true, map_add, map_sub, e]

private theorem proj_mul (R : Tau1SLaxSymMonFunctor) (h : (R.toRing.part 0).Carrier)
    (hh : h + h = R.toRing.one) (s : Bool) {k l : Int}
    (a : (R.toRing.part k).Carrier) (b : (R.toRing.part l).Carrier) :
    proj R h s (R.toRing.mul a b) = R.toRing.mul (proj R h s a) (proj R h s b) := by
  conv_rhs => rw [← proj_mul_left R h hh, ← proj_mul_right R h hh, proj_idem R h hh]

private abbrev fixedPart (R : Tau1SLaxSymMonFunctor) (h : (R.toRing.part 0).Carrier)
    (s : Bool) (k : Int) : AbGroup where
  Carrier := {x : (R.toRing.part k).Carrier // proj R h s x = x}
  zero := ⟨0, (projHom R h s k).map_zero⟩
  add x y := ⟨x.val + y.val, by rw [proj_add, x.property, y.property]⟩
  neg x := ⟨-x.val, by
    change projHom R h s k (-x.val) = -x.val
    rw [map_neg]
    exact congrArg Neg.neg x.property⟩
  add_assoc x y z := Subtype.ext (add_assoc x.val y.val z.val)
  zero_add x := Subtype.ext (zero_add x.val)
  add_zero x := Subtype.ext (add_zero x.val)
  neg_add_cancel x := Subtype.ext (neg_add_cancel x.val)
  add_comm x y := Subtype.ext (add_comm x.val y.val)

private theorem fixed_cast (R : Tau1SLaxSymMonFunctor) (h : (R.toRing.part 0).Carrier)
    (s : Bool) {i j : Int} (e : i = j) (x : (fixedPart R h s i).Carrier) :
    (Eq.ndrec (motive := fun k => (fixedPart R h s k).Carrier) x e).val =
      castPart R.toRing e x.val := by
  subst j
  rfl

private abbrev fixedRing (R : Tau1SLaxSymMonFunctor) (h : (R.toRing.part 0).Carrier)
    (hh : h + h = R.toRing.one) (s : Bool) : ZGradedRing where
  part := fixedPart R h s
  one := ⟨proj R h s R.toRing.one, proj_idem R h hh s _⟩
  mul a b := ⟨R.toRing.mul a.val b.val, by rw [proj_mul_right R h hh, a.property]⟩
  mul_add a b c := Subtype.ext (R.toRing.mul_add a.val b.val c.val)
  add_mul a b c := Subtype.ext (R.toRing.add_mul a.val b.val c.val)
  mul_assoc a b c := Subtype.ext (by rw [fixed_cast]; exact R.toRing.mul_assoc a.val b.val c.val)
  one_mul a := Subtype.ext (by
    rw [fixed_cast]
    change castPart R.toRing _ (R.toRing.mul (proj R h s R.toRing.one) a.val) = a.val
    rw [← proj_mul_right R h hh, ← proj_cast]
    exact (congrArg (proj R h s) (R.toRing.one_mul a.val)).trans a.property)
  mul_one a := Subtype.ext (by
    rw [fixed_cast]
    change castPart R.toRing _ (R.toRing.mul a.val (proj R h s R.toRing.one)) = a.val
    rw [← proj_mul_left R h hh, ← proj_cast]
    exact (congrArg (proj R h s) (R.toRing.mul_one a.val)).trans a.property)

private theorem fixed_comm (R : Tau1SLaxSymMonFunctor) (h : (R.toRing.part 0).Carrier)
    (hh : h + h = R.toRing.one) :
    IsGradedComm (fixedRing R h hh false) := by
  intro k l a b
  apply Subtype.ext
  change (Eq.ndrec (motive := fun j => (fixedPart R h false j).Carrier) _ _).val = _
  rw [fixed_cast]
  change castPart R.toRing _ (R.toRing.mul b.val a.val) = R.toRing.mul a.val b.val
  rw [R.symm_comm]
  have he := (proj_fixed R h hh false (R.toRing.mul a.val b.val)).1
    ((fixedRing R h hh false).mul a b).property
  change (R.sigma (k + l)).toFun (R.toRing.mul a.val b.val) = R.toRing.mul a.val b.val at he
  simp [he]

private theorem fixed_super (R : Tau1SLaxSymMonFunctor) (h : (R.toRing.part 0).Carrier)
    (hh : h + h = R.toRing.one) :
    IsSuperComm (fixedRing R h hh true) := by
  intro k l a b
  have he := (proj_fixed R h hh true (R.toRing.mul a.val b.val)).1
    ((fixedRing R h hh true).mul a b).property
  change (R.sigma (k + l)).toFun (R.toRing.mul a.val b.val) =
    -(R.toRing.mul a.val b.val) at he
  cases e : oddProd k l <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
    apply Subtype.ext <;>
    change (Eq.ndrec (motive := fun j => (fixedPart R h true j).Carrier) _ _).val = _ <;>
    rw [fixed_cast] <;>
    exact (R.symm_comm a.val b.val).trans (by simp only [e, Bool.false_eq_true, if_false, if_true, he])

private def splitIso (R : Tau1SLaxSymMonFunctor) (h : (R.toRing.part 0).Carrier)
    (hh : h + h = R.toRing.one) :
    GradedRingIso R.toRing (gradedRingProd (fixedRing R h hh false) (fixedRing R h hh true)) where
  equiv k :=
    { toFun := fun x => (⟨proj R h false x, proj_idem R h hh false x⟩,
                        ⟨proj R h true x, proj_idem R h hh true x⟩)
      invFun := fun p => p.1.val + p.2.val
      left_inv := proj_sum R h hh
      right_inv := fun p => by
        change (fixedPart R h false k).Carrier × (fixedPart R h true k).Carrier at p
        exact Prod.ext
          (Subtype.ext (by
            change proj R h false (p.1.val + p.2.val) = p.1.val
            rw [proj_add, p.1.property, (show proj R h false p.2.val = 0 from proj_other R h hh true p.2.val p.2.property), add_zero]))
          (Subtype.ext (by
            change proj R h true (p.1.val + p.2.val) = p.2.val
            rw [proj_add, p.2.property, (show proj R h true p.1.val = 0 from proj_other R h hh false p.1.val p.1.property), zero_add])) }
  map_add x y := Prod.ext (Subtype.ext (proj_add R h false x y)) (Subtype.ext (proj_add R h true x y))
  map_one := rfl
  map_mul x y := Prod.ext (Subtype.ext (proj_mul R h hh false x y)) (Subtype.ext (proj_mul R h hh true x y))

private theorem firstClaim (R : Tau1SLaxSymMonFunctor) :
    let ε := (R.sigma 0).toFun R.toRing.one
    castPart R.toRing (Int.add_zero 0) (R.toRing.mul ε ε) = R.toRing.one ∧
    (∀ k (a : (R.toRing.part k).Carrier),
      (R.sigma k).toFun a = castPart R.toRing (Int.zero_add k) (R.toRing.mul ε a) ∧
      castPart R.toRing (Int.zero_add k) (R.toRing.mul ε a) =
        castPart R.toRing (Int.add_zero k) (R.toRing.mul a ε)) ∧
    (∀ {k l : Int} (a : (R.toRing.part k).Carrier) (b : (R.toRing.part l).Carrier),
      castPart R.toRing (Int.add_comm l k) (R.toRing.mul b a) =
        if oddProd k l then
          castPart R.toRing (Int.zero_add (k + l)) (R.toRing.mul ε (R.toRing.mul a b))
        else R.toRing.mul a b) := by
  dsimp only
  refine ⟨?_, fun k a => ⟨left_sigma R k a, (left_sigma R k a).symm.trans (right_sigma R k a)⟩, ?_⟩
  · exact (right_sigma R 0 _).symm.trans (R.sigma_invol 0 R.toRing.one)
  · intro k l a b
    rw [R.symm_comm, ← left_sigma]
private abbrev K := ZMod 8

private structure Coeff where
  a : K
  x : K
  y : K
  w : K

private theorem coeff_ext {p q : Coeff}
    (ha : p.a = q.a) (hx : p.x = q.x) (hy : p.y = q.y) (hw : p.w = q.w) :
    p = q := by
  cases p
  cases q
  cases ha
  cases hx
  cases hy
  cases hw
  rfl

private def cZero : Coeff := ⟨0, 0, 0, 0⟩
private def cOne : Coeff := ⟨1, 0, 0, 0⟩
private def cAdd (p q : Coeff) : Coeff := ⟨p.a + q.a, p.x + q.x, p.y + q.y, p.w + q.w⟩
private def cNeg (p : Coeff) : Coeff := ⟨-p.a, -p.x, -p.y, -p.w⟩
private def cSigma (p : Coeff) : Coeff := ⟨3 * p.a, 3 * p.x, 3 * p.y, 3 * p.w⟩
private def cMul (p q : Coeff) : Coeff :=
  ⟨p.a * q.a, p.a * q.x + p.x * q.a, p.a * q.y + p.y * q.a,
    p.a * q.w + p.w * q.a + p.x * q.y + 3 * p.y * q.x⟩

private def supported (k : Int) (p : Coeff) : Prop :=
  if k % 2 = 0 then p.x = 0 ∧ p.y = 0 else p.a = 0 ∧ p.w = 0

private abbrev examplePart (k : Int) : AbGroup where
  Carrier := {p : Coeff // supported k p}
  zero := ⟨cZero, by unfold supported; split <;> exact ⟨rfl, rfl⟩⟩
  add p q := ⟨cAdd p.val q.val, by
    have hp := p.property
    have hq := q.property
    by_cases e : k % 2 = 0 <;> simp_all [supported, cAdd]⟩
  neg p := ⟨cNeg p.val, by
    have hp := p.property
    by_cases e : k % 2 = 0 <;> simp_all [supported, cNeg]⟩
  add_assoc p q r := Subtype.ext (by apply coeff_ext <;> simp only [cAdd] <;> ring)
  zero_add p := Subtype.ext (by apply coeff_ext <;> simp [cAdd, cZero])
  add_zero p := Subtype.ext (by apply coeff_ext <;> simp [cAdd, cZero])
  neg_add_cancel p := Subtype.ext (by apply coeff_ext <;> simp [cNeg, cAdd, cZero])
  add_comm p q := Subtype.ext (by apply coeff_ext <;> simp only [cAdd] <;> ring)

private theorem supported_mul {k l : Int} {p q : Coeff}
    (hp : supported k p) (hq : supported l q) : supported (k + l) (cMul p q) := by
  by_cases e : k % 2 = 0 <;> by_cases f : l % 2 = 0
  · have g : (k + l) % 2 = 0 := by omega
    simp_all [supported, cMul]
  · have g : (k + l) % 2 ≠ 0 := by omega
    simp_all [supported, cMul]
  · have g : (k + l) % 2 ≠ 0 := by omega
    simp_all [supported, cMul]
  · have g : (k + l) % 2 = 0 := by omega
    simp_all [supported, cMul]

private theorem example_cast {i j : Int} (e : i = j) (p : (examplePart i).Carrier) :
    (Eq.ndrec (motive := fun k => (examplePart k).Carrier) p e).val = p.val := by
  subst j
  rfl

private abbrev exampleRing : ZGradedRing where
  part := examplePart
  one := ⟨cOne, by unfold supported; decide⟩
  mul p q := ⟨cMul p.val q.val, supported_mul p.property q.property⟩
  mul_add p q r := Subtype.ext (by apply coeff_ext <;> simp only [cMul, cAdd] <;> ring)
  add_mul p q r := Subtype.ext (by apply coeff_ext <;> simp only [cMul, cAdd] <;> ring)
  mul_assoc p q r := Subtype.ext (by rw [example_cast]; apply coeff_ext <;> simp only [cMul] <;> ring)
  one_mul p := Subtype.ext (by rw [example_cast]; apply coeff_ext <;> simp [cMul, cOne])
  mul_one p := Subtype.ext (by rw [example_cast]; apply coeff_ext <;> simp [cMul, cOne])

private def exampleSigma (k : Int) : AbHom (examplePart k) (examplePart k) where
  toFun p := ⟨cSigma p.val, by
    have hp := p.property
    by_cases e : k % 2 = 0 <;> simp_all [supported, cSigma]⟩
  map_add p q := Subtype.ext (by apply coeff_ext <;> simp only [cSigma, cAdd] <;> ring)

private theorem three_sq : (3 : K) * 3 = 1 := by decide

private def exampleFunctor : Tau1SLaxSymMonFunctor where
  toRing := exampleRing
  sigma := exampleSigma
  sigma_invol k p := Subtype.ext (by
    apply coeff_ext <;> simp only [exampleSigma, cSigma, ← mul_assoc, three_sq, one_mul])
  sigma_mul_left p q := Subtype.ext (by apply coeff_ext <;> simp only [exampleSigma, cSigma, cMul] <;> ring)
  sigma_mul_right p q := Subtype.ext (by apply coeff_ext <;> simp only [exampleSigma, cSigma, cMul] <;> ring)
  symm_comm {k l} p q := by
    have hp := p.property
    have hq := q.property
    have hc : (castPart exampleRing (Int.add_comm l k) (exampleRing.mul q p)).val =
        cMul q.val p.val := example_cast _ _
    by_cases e : k % 2 = 0 <;> by_cases f : l % 2 = 0 <;>
      simp [oddProd, e, f] <;>
      apply Subtype.ext <;> rw [hc] <;> apply coeff_ext <;>
      simp_all [supported, exampleSigma, cSigma, cMul] <;> ring_nf
    simp only [show (9 : K) = 1 by decide, mul_one]

private def oddX : (exampleRing.part 1).Carrier := ⟨⟨0, 1, 0, 0⟩, by unfold supported; decide⟩
private def oddY : (exampleRing.part 1).Carrier := ⟨⟨0, 0, 1, 0⟩, by unfold supported; decide⟩

private theorem example_not_comm : ¬ IsGradedComm exampleRing := by
  intro hc
  have he := congrArg (fun p : (exampleRing.part (1 + 1)).Carrier => p.val.w) (hc oddX oddY)
  change (3 : K) = 1 at he
  exact (by decide : (3 : K) ≠ 1) he

private theorem example_not_super : ¬ IsSuperComm exampleRing := by
  intro hc
  have he := congrArg (fun p : (exampleRing.part (1 + 1)).Carrier => p.val.w) (hc oddX oddY)
  change (3 : K) = -1 at he
  exact (by decide : (3 : K) ≠ -1) he

private theorem example_idem (p : (exampleRing.part 0).Carrier)
    (hp : exampleRing.mul (k := 0) (l := 0) p p = p) :
    p = (exampleRing.part 0).zero ∨ p = exampleRing.one := by
  have hxy : p.val.x = 0 ∧ p.val.y = 0 := p.property
  have ha := congrArg (fun q : (exampleRing.part 0).Carrier => q.val.a) hp
  have hw := congrArg (fun q : (exampleRing.part 0).Carrier => q.val.w) hp
  change p.val.a * p.val.a = p.val.a at ha
  change p.val.a * p.val.w + p.val.w * p.val.a + p.val.x * p.val.y +
    3 * p.val.y * p.val.x = p.val.w at hw
  have hs : ∀ a : K, a * a = a → a = 0 ∨ a = 1 := by decide
  rcases hs _ ha with e | e
  · left
    apply Subtype.ext
    apply coeff_ext
    · exact e
    · exact hxy.1
    · exact hxy.2
    · simpa [e, hxy.1, cZero] using hw.symm
  · right
    apply Subtype.ext
    apply coeff_ext
    · exact e
    · exact hxy.1
    · exact hxy.2
    · have hww : p.val.w + p.val.w = p.val.w + 0 := by simpa [e, hxy.1] using hw
      exact add_left_cancel hww
private def isoHom {R S : ZGradedRing} (F : GradedRingIso R S) (k : Int) :
    (R.part k).Carrier →+ (S.part k).Carrier :=
  mkHom _ _ (F.equiv k) F.map_add

private theorem iso_zero {R S : ZGradedRing} (F : GradedRingIso R S) (k : Int) :
    F.equiv k (R.part k).zero = (S.part k).zero :=
  (isoHom F k).map_zero

private theorem iso_cast {R S : ZGradedRing} (F : GradedRingIso R S)
    {i j : Int} (e : i = j) (x : (R.part i).Carrier) :
    F.equiv j (castPart R e x) = castPart S e (F.equiv i x) := by
  subst j
  rfl

private theorem iso_comm {R S : ZGradedRing} (F : GradedRingIso R S)
    (hs : IsGradedComm S) : IsGradedComm R := by
  intro k l a b
  apply (F.equiv (k + l)).injective
  rw [iso_cast, F.map_mul, F.map_mul]
  exact hs (F.equiv k a) (F.equiv l b)

private theorem iso_super {R S : ZGradedRing} (F : GradedRingIso R S)
    (hs : IsSuperComm S) : IsSuperComm R := by
  intro k l a b
  apply (F.equiv (k + l)).injective
  rw [iso_cast, F.map_mul]
  have h := hs (F.equiv k a) (F.equiv l b)
  have hn : F.equiv (k + l) ((R.part (k + l)).neg (R.mul a b)) =
      (S.part (k + l)).neg (S.mul (F.equiv k a) (F.equiv l b)) := by
    change isoHom F (k + l) (-R.mul a b) = _
    rw [map_neg]
    exact congrArg (S.part (k + l)).neg (F.map_mul a b)
  cases e : oddProd k l <;>
    simp_all only [Bool.false_eq_true, if_false, if_true, F.map_mul]

private theorem cast_zero (R : ZGradedRing) {i j : Int} (e : i = j) :
    castPart R e (R.part i).zero = (R.part j).zero := by
  subst j
  rfl

private theorem trivial_part (R : ZGradedRing) (he : R.one = (R.part 0).zero) (k : Int) :
    Subsingleton (R.part k).Carrier := by
  have hz (x : (R.part k).Carrier) : x = (R.part k).zero := by
    have hm : R.mul (R.part 0).zero x = (R.part (0 + k)).zero :=
      (mulRight R (k := 0) x).map_zero
    have hu : castPart R (Int.zero_add k) (R.mul R.one x) = x := R.one_mul x
    rw [he, hm, cast_zero] at hu
    exact hu.symm
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

private theorem product_cast (A B : ZGradedRing) {i j : Int} (e : i = j)
    (x : (gradedRingProd A B).part i |>.Carrier) :
    castPart (gradedRingProd A B) e x = (castPart A e x.1, castPart B e x.2) := by
  subst j
  rfl

private theorem trivial_right_comm (A B : ZGradedRing)
    (ha : IsGradedComm A) (hb : B.one = (B.part 0).zero) :
    IsGradedComm (gradedRingProd A B) := by
  intro k l a b
  rw [product_cast]
  exact Prod.ext (ha a.1 b.1) ((trivial_part B hb (k + l)).elim _ _)

private theorem trivial_left_super (A B : ZGradedRing)
    (ha : A.one = (A.part 0).zero) (hb : IsSuperComm B) :
    IsSuperComm (gradedRingProd A B) := by
  intro k l a b
  rw [product_cast]
  have he := hb a.2 b.2
  cases e : oddProd k l <;> simp only [e, Bool.false_eq_true, if_false, if_true] at he ⊢ <;>
    exact Prod.ext ((trivial_part A ha (k + l)).elim _ _) he

private theorem example_indecomposable (A B : ZGradedRing)
    (ha : IsGradedComm A) (hb : IsSuperComm B) :
    IsEmpty (GradedRingIso exampleRing (gradedRingProd A B)) := by
  constructor
  intro F
  let P := gradedRingProd A B
  let e : (P.part 0).Carrier := (A.one, (B.part 0).zero)
  have he : P.mul (k := 0) (l := 0) e e = e :=
    Prod.ext (A.one_mul A.one) ((mulLeft B (k := 0) (l := 0) (B.part 0).zero).map_zero)
  let p := (F.equiv 0).symm e
  have hp : F.equiv 0 p = e := (F.equiv 0).apply_symm_apply e
  have hid : exampleRing.mul (k := 0) (l := 0) p p = p := by
    apply (F.equiv 0).injective
    have hm : F.equiv 0 (exampleRing.mul (k := 0) (l := 0) p p) =
        P.mul (k := 0) (l := 0) (F.equiv 0 p) (F.equiv 0 p) := F.map_mul p p
    rw [hm, hp]
    exact he
  rcases example_idem p hid with hz | hu
  · have hh : e = (P.part 0).zero := hp.symm.trans
      ((congrArg (F.equiv 0) hz).trans (iso_zero F 0))
    exact example_not_super (iso_super F (trivial_left_super A B (congrArg Prod.fst hh) hb))
  · have hh : e = P.one := hp.symm.trans ((congrArg (F.equiv 0) hu).trans F.map_one)
    exact example_not_comm (iso_comm F (trivial_right_comm A B ha (congrArg Prod.snd hh).symm))

end OMA.Mo403355Aux

open OMA.Mo403355Aux in
theorem OMA.solution : type_of% @OMA.S_mo_403355.main := by
  refine ⟨firstClaim, ?_, ?_⟩
  · intro R hR
    obtain ⟨h, hh⟩ := hR
    exact ⟨fixedRing R h hh false, fixedRing R h hh true, fixed_comm R h hh,
      fixed_super R h hh, ⟨splitIso R h hh⟩⟩
  · exact ⟨exampleFunctor, example_not_comm, example_not_super, example_indecomposable⟩
