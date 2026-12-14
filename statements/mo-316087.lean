import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_316087

/-!
# Strict Units in A-Infinity Algebras (MO 316087)

We formalize the structural reasons why strict units e in an A-infinity algebra
(A, m_1, m_2, m_3, ...) must satisfy m_1(e) = 0 and m_n(..., e, ...) = 0 for n >= 3:
1. Automatic uniqueness and m_1(e) = 0: any two m_2-units coincide, and the n = 2
   Stasheff identity forces m_1(e) = 0 automatically.
2. Stasheff n = 4 rigidity: for any m_2-unit e in an A-infinity algebra (with m_4 = 0),
   the n = 4 Stasheff identity forces m_3(e, e, e) = 0 automatically; moreover,
   vanishing of m_3 on pairs of units (m_3(e, e, x) = 0 and m_3(x, e, e) = 0)
   forces m_3(e, a, b) = m_3(a, e, b) = m_3(a, b, e) = 0 for all a, b.
3. Universal unitalization adjunction: every non-unital A-infinity algebra A
   admits a canonical strictly unital extension A_+ = R + A (with m_3^+ vanishing
   whenever any slot is 1), and restriction to ker(eps) gives a canonical equivalence
   StrictUnitalAInfHom (unitalize A) B ~ NonUnitalAInfHom A (augIdeal B).
4. Normalized-bar descent characterization: for an augmented A-infinity algebra
   (B, e, eps), m_3 descends to the reduced quotient B / R.e (i.e. depends only on
   the reduced projections b - eps(b).e) if and only if m_3 vanishes whenever any
   argument is the unit e.
5. Non-degenerate positive and negative witnesses over Z:
   - Positive witness: unitalize of a genuinely non-dg (m_3 != 0) non-unital
     A-infinity algebra over Z yields a strictly unital A-infinity algebra with
     m_3^+ != 0 yet vanishing on 1 in every slot.
   - Negative witness: on Z with m_2(a, b) = a * b and m_3(a, b, c) = a * b * c,
     violating m_3(1, 1, 1) = 0 breaks the n = 4 Stasheff identity (2 != 1).
-/

/-! ### Algebraic Infrastructure -/

/-- A commutative ring. -/
structure CRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- A left R-module over a commutative ring R. -/
structure RMod (R : CRing) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  smul_add : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b)
  add_smul : ∀ r s a, smul (R.add r s) a = add (smul r a) (smul s a)
  mul_smul : ∀ r s a, smul (R.mul r s) a = smul r (smul s a)
  one_smul : ∀ a, smul R.one a = a

/-- Subtraction in an R-module. -/
def RMod.sub {R : CRing} (M : RMod R) (a b : M.Carrier) : M.Carrier :=
  M.add a (M.neg b)

/-! ### A-Infinity Algebras (Arities 1, 2, 3 with Stasheff Identities S_1..S_4) -/

/-- A (non-unital) A-infinity algebra over R with operations m_1, m_2, m_3
(and m_k = 0 for k >= 4) satisfying the Stasheff identities S_1, S_2, S_3, S_4. -/
structure AInfAlg (R : CRing) extends RMod R where
  m1 : Carrier → Carrier
  m2 : Carrier → Carrier → Carrier
  m3 : Carrier → Carrier → Carrier → Carrier
  m1_add : ∀ a b, m1 (add a b) = add (m1 a) (m1 b)
  m1_smul : ∀ r a, m1 (smul r a) = smul r (m1 a)
  m2_add_left : ∀ a b c, m2 (add a b) c = add (m2 a c) (m2 b c)
  m2_add_right : ∀ a b c, m2 a (add b c) = add (m2 a b) (m2 a c)
  m2_smul_left : ∀ r a b, m2 (smul r a) b = smul r (m2 a b)
  m2_smul_right : ∀ r a b, m2 a (smul r b) = smul r (m2 a b)
  m3_add_1 : ∀ a1 a2 b c, m3 (add a1 a2) b c = add (m3 a1 b c) (m3 a2 b c)
  m3_add_2 : ∀ a b1 b2 c, m3 a (add b1 b2) c = add (m3 a b1 c) (m3 a b2 c)
  m3_add_3 : ∀ a b c1 c2, m3 a b (add c1 c2) = add (m3 a b c1) (m3 a b c2)
  m3_smul_1 : ∀ r a b c, m3 (smul r a) b c = smul r (m3 a b c)
  m3_smul_2 : ∀ r a b c, m3 a (smul r b) c = smul r (m3 a b c)
  m3_smul_3 : ∀ r a b c, m3 a b (smul r c) = smul r (m3 a b c)
  stasheff1 : ∀ a, m1 (m1 a) = zero
  stasheff2 : ∀ a b, m1 (m2 a b) = add (m2 (m1 a) b) (m2 a (m1 b))
  stasheff3 : ∀ a b c,
    toRMod.sub (m2 (m2 a b) c) (m2 a (m2 b c)) =
      add (add (m1 (m3 a b c)) (m3 (m1 a) b c)) (add (m3 a (m1 b) c) (m3 a b (m1 c)))
  stasheff4 : ∀ a b c d,
    add (m2 (m3 a b c) d) (m2 a (m3 b c d)) =
      add (toRMod.sub (m3 (m2 a b) c d) (m3 a (m2 b c) d)) (m3 a b (m2 c d))

/-- An m_2-unit e in an A-infinity algebra. -/
def IsM2Unit {R : CRing} (A : AInfAlg R) (e : A.Carrier) : Prop :=
  (∀ x, A.m2 e x = x) ∧ (∀ x, A.m2 x e = x)

/-- The strict unit vanishing condition on higher operations m_3(..., e, ...) = 0. -/
def IsStrictHigherUnit {R : CRing} (A : AInfAlg R) (e : A.Carrier) : Prop :=
  (∀ a b, A.m3 e a b = A.zero) ∧
  (∀ a b, A.m3 a e b = A.zero) ∧
  (∀ a b, A.m3 a b e = A.zero)

/-- A strictly unital A-infinity algebra over R. -/
structure StrictUnitalAInf (R : CRing) extends AInfAlg R where
  unit : Carrier
  m1_unit : m1 unit = zero
  m2_unit_left : ∀ x, m2 unit x = x
  m2_unit_right : ∀ x, m2 x unit = x
  m3_unit_1 : ∀ a b, m3 unit a b = zero
  m3_unit_2 : ∀ a b, m3 a unit b = zero
  m3_unit_3 : ∀ a b, m3 a b unit = zero

/-- An augmented strictly unital A-infinity algebra (B, unit, eps : B -> R). -/
structure AugStrictUnitalAInf (R : CRing) extends StrictUnitalAInf R where
  eps : Carrier → R.Carrier
  eps_add : ∀ a b, eps (add a b) = R.add (eps a) (eps b)
  eps_smul : ∀ r a, eps (smul r a) = R.mul r (eps a)
  eps_unit : eps unit = R.one
  eps_m1 : ∀ a, eps (m1 a) = R.zero
  eps_m2 : ∀ a b, eps (m2 a b) = R.mul (eps a) (eps b)
  eps_m3 : ∀ a b c, eps (m3 a b c) = R.zero

/-- Strict morphism of non-unital A-infinity algebras. -/
structure AInfHom {R : CRing} (A B : AInfAlg R) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ a b, toFun (A.add a b) = B.add (toFun a) (toFun b)
  map_smul : ∀ r a, toFun (A.smul r a) = B.smul r (toFun a)
  map_m1 : ∀ a, toFun (A.m1 a) = B.m1 (toFun a)
  map_m2 : ∀ a b, toFun (A.m2 a b) = B.m2 (toFun a) (toFun b)
  map_m3 : ∀ a b c, toFun (A.m3 a b c) = B.m3 (toFun a) (toFun b) (toFun c)

/-- Strict unital augmented morphism between augmented strictly unital A-infinity algebras. -/
structure AugStrictUnitalAInfHom {R : CRing} (A B : AugStrictUnitalAInf R)
    extends AInfHom A.toAInfAlg B.toAInfAlg where
  map_unit : toFun A.unit = B.unit
  map_eps : ∀ a, B.eps (toFun a) = A.eps a

/-- The augmentation ideal ker(eps) of an augmented strictly unital A-infinity algebra,
as a non-unital A-infinity algebra. -/
abbrev augIdealAInf {R : CRing} (B : AugStrictUnitalAInf R) : AInfAlg R where
  Carrier := { x : B.Carrier // B.eps x = R.zero }
  zero := ⟨B.zero, by
    have h := B.eps_add B.zero B.zero
    rw [B.zero_add] at h
    have h1 := congrArg (R.add (R.neg (B.eps B.zero))) h
    rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h1
    exact h1.symm⟩
  add := fun x y => ⟨B.add x.1 y.1, by rw [B.eps_add, x.2, y.2, R.zero_add]⟩
  neg := fun x => ⟨B.neg x.1, by
    have h0 := B.eps_add (B.neg x.1) x.1
    rw [B.add_left_neg, x.2, R.add_zero] at h0
    have hz : B.eps B.zero = R.zero := by
      have hz0 := B.eps_add B.zero B.zero
      rw [B.zero_add] at hz0
      have h1 := congrArg (R.add (R.neg (B.eps B.zero))) hz0
      rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h1
      exact h1.symm
    rw [hz] at h0
    exact h0.symm⟩
  smul := fun r x => ⟨B.smul r x.1, by
    rw [B.eps_smul, x.2]
    have h0 := R.left_distrib r R.zero R.zero
    rw [R.zero_add] at h0
    have h1 := congrArg (R.add (R.neg (R.mul r R.zero))) h0
    rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h1
    exact h1.symm⟩
  add_assoc := fun a b c => Subtype.ext (B.add_assoc a.1 b.1 c.1)
  zero_add := fun a => Subtype.ext (B.zero_add a.1)
  add_zero := fun a => Subtype.ext (B.add_zero a.1)
  add_left_neg := fun a => Subtype.ext (B.add_left_neg a.1)
  add_comm := fun a b => Subtype.ext (B.add_comm a.1 b.1)
  smul_add := fun r a b => Subtype.ext (B.smul_add r a.1 b.1)
  add_smul := fun r s a => Subtype.ext (B.add_smul r s a.1)
  mul_smul := fun r s a => Subtype.ext (B.mul_smul r s a.1)
  one_smul := fun a => Subtype.ext (B.one_smul a.1)
  m1 := fun x => ⟨B.m1 x.1, B.eps_m1 x.1⟩
  m2 := fun x y => ⟨B.m2 x.1 y.1, by
    rw [B.eps_m2, x.2, y.2]
    have h0 := R.left_distrib R.zero R.zero R.zero
    rw [R.zero_add] at h0
    have h1 := congrArg (R.add (R.neg (R.mul R.zero R.zero))) h0
    rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h1
    exact h1.symm⟩
  m3 := fun x y z => ⟨B.m3 x.1 y.1 z.1, B.eps_m3 x.1 y.1 z.1⟩
  m1_add := fun a b => Subtype.ext (B.m1_add a.1 b.1)
  m1_smul := fun r a => Subtype.ext (B.m1_smul r a.1)
  m2_add_left := fun a b c => Subtype.ext (B.m2_add_left a.1 b.1 c.1)
  m2_add_right := fun a b c => Subtype.ext (B.m2_add_right a.1 b.1 c.1)
  m2_smul_left := fun r a b => Subtype.ext (B.m2_smul_left r a.1 b.1)
  m2_smul_right := fun r a b => Subtype.ext (B.m2_smul_right r a.1 b.1)
  m3_add_1 := fun a1 a2 b c => Subtype.ext (B.m3_add_1 a1.1 a2.1 b.1 c.1)
  m3_add_2 := fun a b1 b2 c => Subtype.ext (B.m3_add_2 a.1 b1.1 b2.1 c.1)
  m3_add_3 := fun a b c1 c2 => Subtype.ext (B.m3_add_3 a.1 b.1 c1.1 c2.1)
  m3_smul_1 := fun r a b c => Subtype.ext (B.m3_smul_1 r a.1 b.1 c.1)
  m3_smul_2 := fun r a b c => Subtype.ext (B.m3_smul_2 r a.1 b.1 c.1)
  m3_smul_3 := fun r a b c => Subtype.ext (B.m3_smul_3 r a.1 b.1 c.1)
  stasheff1 := fun a => Subtype.ext (B.stasheff1 a.1)
  stasheff2 := fun a b => Subtype.ext (B.stasheff2 a.1 b.1)
  stasheff3 := fun a b c => Subtype.ext (B.stasheff3 a.1 b.1 c.1)
  stasheff4 := fun a b c d => Subtype.ext (B.stasheff4 a.1 b.1 c.1 d.1)

/-- Canonical unitalization A_+ = R + A of a non-unital A-infinity algebra A,
adjoining a strict unit (1, 0) with m_3^+ vanishing on any unit argument. -/
abbrev unitalize {R : CRing} (A : AInfAlg R) : AugStrictUnitalAInf R where
  Carrier := R.Carrier × A.Carrier
  zero := (R.zero, A.zero)
  add := fun p q => (R.add p.1 q.1, A.add p.2 q.2)
  neg := fun p => (R.neg p.1, A.neg p.2)
  smul := fun r p => (R.mul r p.1, A.smul r p.2)
  add_assoc := fun a b c => Prod.ext (R.add_assoc _ _ _) (A.add_assoc _ _ _)
  zero_add := fun a => Prod.ext (R.zero_add _) (A.zero_add _)
  add_zero := fun a => Prod.ext (R.add_zero _) (A.add_zero _)
  add_left_neg := fun a => Prod.ext (R.add_left_neg _) (A.add_left_neg _)
  add_comm := fun a b => Prod.ext (R.add_comm _ _) (A.add_comm _ _)
  smul_add := fun r a b => Prod.ext (R.left_distrib _ _ _) (A.smul_add _ _ _)
  add_smul := fun r s a => Prod.ext (R.right_distrib _ _ _) (A.add_smul _ _ _)
  mul_smul := fun r s a => Prod.ext (R.mul_assoc _ _ _) (A.mul_smul _ _ _)
  one_smul := fun a => Prod.ext (R.one_mul _) (A.one_smul _)
  m1 := fun p => (R.zero, A.m1 p.2)
  m2 := fun p q => (R.mul p.1 q.1, A.add (A.add (A.smul p.1 q.2) (A.smul q.1 p.2)) (A.m2 p.2 q.2))
  m3 := fun p q s => (R.zero, A.m3 p.2 q.2 s.2)
  m1_add := fun a b => Prod.ext (R.zero_add R.zero).symm (A.m1_add a.2 b.2)
  m1_smul := fun r a => Prod.ext (by
    have h0 := R.left_distrib r R.zero R.zero
    rw [R.zero_add] at h0
    have h1 := congrArg (R.add (R.neg (R.mul r R.zero))) h0
    rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h1
    exact h1) (A.m1_smul r a.2)
  m2_add_left := fun a b c => Prod.ext (R.right_distrib a.1 b.1 c.1) (by
    dsimp only
    rw [A.add_smul, A.smul_add, A.m2_add_left]
    have h4 : ∀ u v s t : A.Carrier,
        A.add (A.add u v) (A.add s t) = A.add (A.add u s) (A.add v t) := fun u v s t => by
      rw [A.add_assoc u v, ← A.add_assoc v s, A.add_comm v s, A.add_assoc s v, ← A.add_assoc u s]
    rw [h4 (A.smul a.1 c.2) (A.smul b.1 c.2) (A.smul c.1 a.2) (A.smul c.1 b.2),
      h4 (A.add (A.smul a.1 c.2) (A.smul c.1 a.2)) (A.add (A.smul b.1 c.2) (A.smul c.1 b.2))
        (A.m2 a.2 c.2) (A.m2 b.2 c.2)])
  m2_add_right := fun a b c => Prod.ext (R.left_distrib a.1 b.1 c.1) (by
    dsimp only
    rw [A.smul_add, A.add_smul, A.m2_add_right]
    have h4 : ∀ u v s t : A.Carrier,
        A.add (A.add u v) (A.add s t) = A.add (A.add u s) (A.add v t) := fun u v s t => by
      rw [A.add_assoc u v, ← A.add_assoc v s, A.add_comm v s, A.add_assoc s v, ← A.add_assoc u s]
    rw [h4 (A.smul a.1 b.2) (A.smul a.1 c.2) (A.smul b.1 a.2) (A.smul c.1 a.2),
      h4 (A.add (A.smul a.1 b.2) (A.smul b.1 a.2)) (A.add (A.smul a.1 c.2) (A.smul c.1 a.2))
        (A.m2 a.2 b.2) (A.m2 a.2 c.2)])
  m2_smul_left := fun r a b => Prod.ext (R.mul_assoc r a.1 b.1) (by
    dsimp only
    rw [A.mul_smul, ← A.mul_smul b.1 r, R.mul_comm b.1 r, A.mul_smul, A.m2_smul_left,
      A.smul_add, A.smul_add])
  m2_smul_right := fun r a b => Prod.ext (by
    dsimp only; rw [← R.mul_assoc, R.mul_comm a.1 r, R.mul_assoc]) (by
    dsimp only
    rw [← A.mul_smul a.1 r, R.mul_comm a.1 r, A.mul_smul, A.mul_smul, A.m2_smul_right,
      A.smul_add, A.smul_add])
  m3_add_1 := fun a1 a2 b c => Prod.ext (R.zero_add R.zero).symm (A.m3_add_1 a1.2 a2.2 b.2 c.2)
  m3_add_2 := fun a b1 b2 c => Prod.ext (R.zero_add R.zero).symm (A.m3_add_2 a.2 b1.2 b2.2 c.2)
  m3_add_3 := fun a b c1 c2 => Prod.ext (R.zero_add R.zero).symm (A.m3_add_3 a.2 b.2 c1.2 c2.2)
  m3_smul_1 := fun r a b c => Prod.ext (by
    have h0 := R.left_distrib r R.zero R.zero
    rw [R.zero_add] at h0
    have h1 := congrArg (R.add (R.neg (R.mul r R.zero))) h0
    rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h1
    exact h1) (A.m3_smul_1 r a.2 b.2 c.2)
  m3_smul_2 := fun r a b c => Prod.ext (by
    have h0 := R.left_distrib r R.zero R.zero
    rw [R.zero_add] at h0
    have h1 := congrArg (R.add (R.neg (R.mul r R.zero))) h0
    rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h1
    exact h1) (A.m3_smul_2 r a.2 b.2 c.2)
  m3_smul_3 := fun r a b c => Prod.ext (by
    have h0 := R.left_distrib r R.zero R.zero
    rw [R.zero_add] at h0
    have h1 := congrArg (R.add (R.neg (R.mul r R.zero))) h0
    rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h1
    exact h1) (A.m3_smul_3 r a.2 b.2 c.2)
  stasheff1 := fun a => Prod.ext rfl (A.stasheff1 a.2)
  stasheff2 := fun a b => Prod.ext (by
    have hzr : ∀ r : R.Carrier, R.mul R.zero r = R.zero := fun r => by
      have h0 := R.right_distrib R.zero R.zero r
      rw [R.zero_add] at h0
      have h1 := congrArg (R.add (R.neg (R.mul R.zero r))) h0
      rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h1
      exact h1.symm
    have hrz : ∀ r : R.Carrier, R.mul r R.zero = R.zero := fun r => by
      rw [R.mul_comm]; exact hzr r
    dsimp only; rw [hzr, hrz, R.zero_add]) (by
    have hzs : ∀ x : A.Carrier, A.smul R.zero x = A.zero := fun x => by
      have h0 := A.add_smul R.zero R.zero x
      rw [R.zero_add] at h0
      have h1 := congrArg (A.add (A.neg (A.smul R.zero x))) h0
      rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h1
      exact h1.symm
    have h4 : ∀ u v s t : A.Carrier,
        A.add (A.add u v) (A.add s t) = A.add (A.add u s) (A.add v t) := fun u v s t => by
      rw [A.add_assoc u v, ← A.add_assoc v s, A.add_comm v s, A.add_assoc s v, ← A.add_assoc u s]
    dsimp only
    rw [A.m1_add, A.m1_add, A.m1_smul, A.m1_smul, A.stasheff2, hzs, hzs, A.zero_add, A.add_zero,
      A.add_comm (A.smul a.1 (A.m1 b.2)), h4])
  stasheff3 := fun a b c => Prod.ext (by
    dsimp only [RMod.sub]
    rw [R.mul_assoc, R.add_comm (R.mul a.1 (R.mul b.1 c.1)), R.add_left_neg,
      R.zero_add, R.zero_add]) (by
    have hneg : ∀ u v : A.Carrier, A.neg (A.add u v) = A.add (A.neg u) (A.neg v) := fun u v => by
      have h0 : A.add (A.add (A.neg u) (A.neg v)) (A.add u v) = A.zero := by
        rw [A.add_assoc (A.neg u), ← A.add_assoc (A.neg v), A.add_comm (A.neg v) u,
          A.add_assoc u, A.add_left_neg, A.add_zero, A.add_left_neg]
      have h1 := congrArg (fun z => A.add z (A.neg (A.add u v))) h0
      rw [A.zero_add, A.add_assoc, A.add_comm (A.add u v), A.add_left_neg, A.add_zero] at h1
      exact h1.symm
    have h4 : ∀ u v s t : A.Carrier,
        A.add (A.add u v) (A.add s t) = A.add (A.add u s) (A.add v t) := fun u v s t => by
      rw [A.add_assoc u v, ← A.add_assoc v s, A.add_comm v s, A.add_assoc s v, ← A.add_assoc u s]
    dsimp only [RMod.sub]
    rw [A.smul_add, A.smul_add, A.smul_add, A.smul_add,
      A.m2_add_left, A.m2_add_left, A.m2_add_right, A.m2_add_right,
      A.m2_smul_left, A.m2_smul_left, A.m2_smul_right, A.m2_smul_right,
      ← A.mul_smul, ← A.mul_smul, ← A.mul_smul, ← A.mul_smul,
      R.mul_comm c.1 a.1, R.mul_comm c.1 b.1]
    rw [hneg, hneg, hneg, hneg, hneg, hneg]
    have h6 : ∀ p1 p2 p3 p4 p5 p6 q1 q2 : A.Carrier,
        A.add (A.add (A.add p1 (A.add (A.add p2 p3) p4)) (A.add (A.add p5 p6) q1))
          (A.add (A.add (A.add (A.add (A.neg p1) (A.neg p2)) (A.neg p5)) (A.neg p3))
            (A.add (A.add (A.neg p6) (A.neg p4)) (A.neg q2))) = A.toRMod.sub q1 q2 := by
      intro p1 p2 p3 p4 p5 p6 q1 q2
      have hpair : ∀ x : A.Carrier, A.add x (A.neg x) = A.zero := fun x => by
        rw [A.add_comm, A.add_left_neg]
      rw [h4 (A.add p1 (A.add (A.add p2 p3) p4)) (A.add (A.add p5 p6) q1)
            (A.add (A.add (A.add (A.neg p1) (A.neg p2)) (A.neg p5)) (A.neg p3))
            (A.add (A.add (A.neg p6) (A.neg p4)) (A.neg q2))]
      rw [h4 (A.add p5 p6) q1 (A.add (A.neg p6) (A.neg p4)) (A.neg q2),
        h4 p5 p6 (A.neg p6) (A.neg p4), A.add_comm p6 (A.neg p4),
        h4 p5 (A.neg p6) (A.neg p4) p6, A.add_left_neg, A.add_zero, A.add_comm p5 (A.neg p4)]
      rw [← A.add_assoc]
      have hzero : A.add (A.add (A.add p1 (A.add (A.add p2 p3) p4))
            (A.add (A.add (A.add (A.neg p1) (A.neg p2)) (A.neg p5)) (A.neg p3)))
          (A.add (A.neg p4) p5) = A.zero := by
        rw [A.add_assoc (A.add (A.neg p1) (A.neg p2)) (A.neg p5),
          h4 p1 (A.add (A.add p2 p3) p4) (A.add (A.neg p1) (A.neg p2)) (A.add (A.neg p5) (A.neg p3)),
          ← A.add_assoc p1 (A.neg p1), hpair p1, A.zero_add,
          A.add_comm (A.add p2 p3) p4, h4 p4 (A.add p2 p3) (A.neg p5) (A.neg p3),
          A.add_assoc p2 p3, hpair p3, A.add_zero,
          A.add_assoc (A.neg p2), A.add_comm (A.add p4 (A.neg p5)) p2,
          A.add_assoc p2 (A.add p4 (A.neg p5)), ← A.add_assoc (A.neg p2) p2,
          A.add_left_neg, A.zero_add, h4 p4 (A.neg p5) (A.neg p4) p5,
          hpair p4, A.add_left_neg, A.zero_add]
      rw [hzero, A.zero_add]
      rfl
    have heq := h6 (A.smul (R.mul a.1 b.1) c.2) (A.smul (R.mul a.1 c.1) b.2)
      (A.smul (R.mul b.1 c.1) a.2) (A.smul c.1 (A.m2 a.2 b.2))
      (A.smul a.1 (A.m2 b.2 c.2)) (A.smul b.1 (A.m2 a.2 c.2))
      (A.m2 (A.m2 a.2 b.2) c.2) (A.m2 a.2 (A.m2 b.2 c.2))
    rw [heq, A.stasheff3])
  stasheff4 := fun a b c d => Prod.ext (by
    have hzr : ∀ r : R.Carrier, R.mul R.zero r = R.zero := fun r => by
      have h0 := R.right_distrib R.zero R.zero r
      rw [R.zero_add] at h0
      have h1 := congrArg (R.add (R.neg (R.mul R.zero r))) h0
      rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h1
      exact h1.symm
    have hrz : ∀ r : R.Carrier, R.mul r R.zero = R.zero := fun r => by
      rw [R.mul_comm]; exact hzr r
    have hnz : R.neg R.zero = R.zero := by
      rw [← R.add_zero (R.neg R.zero), R.add_left_neg]
    dsimp only [RMod.sub]
    rw [hzr, hrz, hnz, R.zero_add, R.zero_add]) (by
    have hzs : ∀ x : A.Carrier, A.smul R.zero x = A.zero := fun x => by
      have h0 := A.add_smul R.zero R.zero x
      rw [R.zero_add] at h0
      have h1 := congrArg (A.add (A.neg (A.smul R.zero x))) h0
      rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h1
      exact h1.symm
    have hneg : ∀ u v : A.Carrier, A.neg (A.add u v) = A.add (A.neg u) (A.neg v) := fun u v => by
      have h0 : A.add (A.add (A.neg u) (A.neg v)) (A.add u v) = A.zero := by
        rw [A.add_assoc (A.neg u), ← A.add_assoc (A.neg v), A.add_comm (A.neg v) u,
          A.add_assoc u, A.add_left_neg, A.add_zero, A.add_left_neg]
      have h1 := congrArg (fun z => A.add z (A.neg (A.add u v))) h0
      rw [A.zero_add, A.add_assoc, A.add_comm (A.add u v), A.add_left_neg, A.add_zero] at h1
      exact h1.symm
    have h4 : ∀ u v s t : A.Carrier,
        A.add (A.add u v) (A.add s t) = A.add (A.add u s) (A.add v t) := fun u v s t => by
      rw [A.add_assoc u v, ← A.add_assoc v s, A.add_comm v s, A.add_assoc s v, ← A.add_assoc u s]
    have hpair : ∀ x : A.Carrier, A.add x (A.neg x) = A.zero := fun x => by
      rw [A.add_comm, A.add_left_neg]
    dsimp only [RMod.sub]
    rw [hzs, hzs, A.zero_add, A.add_zero,
      A.m3_add_1, A.m3_add_1, A.m3_smul_1, A.m3_smul_1,
      A.m3_add_2, A.m3_add_2, A.m3_smul_2, A.m3_smul_2,
      A.m3_add_3, A.m3_add_3, A.m3_smul_3, A.m3_smul_3,
      hneg, hneg,
      h4 (A.smul d.1 (A.m3 a.2 b.2 c.2)) (A.m2 (A.m3 a.2 b.2 c.2) d.2)
         (A.smul a.1 (A.m3 b.2 c.2 d.2)) (A.m2 a.2 (A.m3 b.2 c.2 d.2)),
      A.stasheff4]
    -- Match the remaining r_i terms on the RHS
    have hrhs : ∀ t1 t2 t3 t4 q1 q2 q3 : A.Carrier,
        A.add (A.add t4 t1) (A.add (A.add q1 (A.neg q2)) q3) =
        A.add (A.add (A.add (A.add t1 t2) q1) (A.add (A.add (A.neg t2) (A.neg t3)) (A.neg q2)))
          (A.add (A.add t3 t4) q3) := by
      intro t1 t2 t3 t4 q1 q2 q3
      rw [h4 (A.add t1 t2) q1 (A.add (A.neg t2) (A.neg t3)) (A.neg q2),
        A.add_assoc t1 t2, ← A.add_assoc t2 (A.neg t2), hpair t2, A.zero_add,
        h4 (A.add t1 (A.neg t3)) (A.add q1 (A.neg q2)) (A.add t3 t4) q3,
        A.add_assoc t1 (A.neg t3), ← A.add_assoc (A.neg t3) t3, A.add_left_neg, A.zero_add,
        A.add_comm t1 t4]
    exact hrhs (A.smul a.1 (A.m3 b.2 c.2 d.2)) (A.smul b.1 (A.m3 a.2 c.2 d.2))
      (A.smul c.1 (A.m3 a.2 b.2 d.2)) (A.smul d.1 (A.m3 a.2 b.2 c.2))
      (A.m3 (A.m2 a.2 b.2) c.2 d.2) (A.m3 a.2 (A.m2 b.2 c.2) d.2) (A.m3 a.2 b.2 (A.m2 c.2 d.2)))
  unit := (R.one, A.zero)
  m1_unit := Prod.ext rfl (by
    have h0 := A.m1_add A.zero A.zero
    rw [A.zero_add] at h0
    have h1 := congrArg (A.add (A.neg (A.m1 A.zero))) h0
    rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h1
    exact h1.symm)
  m2_unit_left := fun x => Prod.ext (R.one_mul x.1) (by
    have hsz : ∀ r : R.Carrier, A.smul r A.zero = A.zero := fun r => by
      have h0 := A.smul_add r A.zero A.zero
      rw [A.zero_add] at h0
      have h1 := congrArg (A.add (A.neg (A.smul r A.zero))) h0
      rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h1
      exact h1.symm
    have hm2z : ∀ y : A.Carrier, A.m2 A.zero y = A.zero := fun y => by
      have h0 := A.m2_add_left A.zero A.zero y
      rw [A.zero_add] at h0
      have h1 := congrArg (A.add (A.neg (A.m2 A.zero y))) h0
      rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h1
      exact h1.symm
    dsimp only
    rw [A.one_smul, hsz, hm2z, A.add_zero, A.add_zero])
  m2_unit_right := fun x => Prod.ext (R.mul_one x.1) (by
    have hsz : ∀ r : R.Carrier, A.smul r A.zero = A.zero := fun r => by
      have h0 := A.smul_add r A.zero A.zero
      rw [A.zero_add] at h0
      have h1 := congrArg (A.add (A.neg (A.smul r A.zero))) h0
      rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h1
      exact h1.symm
    have hm2z : ∀ y : A.Carrier, A.m2 y A.zero = A.zero := fun y => by
      have h0 := A.m2_add_right y A.zero A.zero
      rw [A.zero_add] at h0
      have h1 := congrArg (A.add (A.neg (A.m2 y A.zero))) h0
      rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h1
      exact h1.symm
    dsimp only
    rw [hsz, A.one_smul, hm2z, A.zero_add, A.add_zero])
  m3_unit_1 := fun a b => Prod.ext rfl (by
    have h0 := A.m3_add_1 A.zero A.zero a.2 b.2
    rw [A.zero_add] at h0
    have h1 := congrArg (A.add (A.neg (A.m3 A.zero a.2 b.2))) h0
    rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h1
    exact h1.symm)
  m3_unit_2 := fun a b => Prod.ext rfl (by
    have h0 := A.m3_add_2 a.2 A.zero A.zero b.2
    rw [A.zero_add] at h0
    have h1 := congrArg (A.add (A.neg (A.m3 a.2 A.zero b.2))) h0
    rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h1
    exact h1.symm)
  m3_unit_3 := fun a b => Prod.ext rfl (by
    have h0 := A.m3_add_3 a.2 b.2 A.zero A.zero
    rw [A.zero_add] at h0
    have h1 := congrArg (A.add (A.neg (A.m3 a.2 b.2 A.zero))) h0
    rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h1
    exact h1.symm)
  eps := fun p => p.1
  eps_add := fun _ _ => rfl
  eps_smul := fun _ _ => rfl
  eps_unit := rfl
  eps_m1 := fun _ => rfl
  eps_m2 := fun _ _ => rfl
  eps_m3 := fun _ _ _ => rfl

/-- Canonical restriction map AugStrictUnitalAInfHom (unitalize A) B -> AInfHom A (augIdealAInf B). -/
def restrictToIdeal {R : CRing} (A : AInfAlg R) (B : AugStrictUnitalAInf R)
    (f : AugStrictUnitalAInfHom (unitalize A) B) : AInfHom A (augIdealAInf B) where
  toFun := fun a => ⟨f.toFun (R.zero, a), f.map_eps (R.zero, a)⟩
  map_add := fun a b => Subtype.ext (by
    have h := f.map_add (R.zero, a) (R.zero, b)
    change f.toFun (R.add R.zero R.zero, A.add a b) = B.add (f.toFun (R.zero, a)) (f.toFun (R.zero, b)) at h
    rw [R.zero_add] at h
    exact h)
  map_smul := fun r a => Subtype.ext (by
    have h := f.map_smul r (R.zero, a)
    change f.toFun (R.mul r R.zero, A.smul r a) = B.smul r (f.toFun (R.zero, a)) at h
    have hrz : R.mul r R.zero = R.zero := by
      have h0 := R.left_distrib r R.zero R.zero
      rw [R.zero_add] at h0
      have h1 := congrArg (R.add (R.neg (R.mul r R.zero))) h0
      rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h1
      exact h1.symm
    rw [hrz] at h
    exact h)
  map_m1 := fun a => Subtype.ext (f.map_m1 (R.zero, a))
  map_m2 := fun a b => Subtype.ext (by
    have h := f.map_m2 (R.zero, a) (R.zero, b)
    change f.toFun (R.mul R.zero R.zero, A.add (A.add (A.smul R.zero b) (A.smul R.zero a)) (A.m2 a b)) =
      B.m2 (f.toFun (R.zero, a)) (f.toFun (R.zero, b)) at h
    have hrz : R.mul R.zero R.zero = R.zero := by
      have h0 := R.left_distrib R.zero R.zero R.zero
      rw [R.zero_add] at h0
      have h1 := congrArg (R.add (R.neg (R.mul R.zero R.zero))) h0
      rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h1
      exact h1.symm
    have hzs : ∀ x : A.Carrier, A.smul R.zero x = A.zero := fun x => by
      have h0 := A.add_smul R.zero R.zero x
      rw [R.zero_add] at h0
      have h1 := congrArg (A.add (A.neg (A.smul R.zero x))) h0
      rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h1
      exact h1.symm
    rw [hrz, hzs, hzs, A.zero_add, A.zero_add] at h
    exact h)
  map_m3 := fun a b c => Subtype.ext (f.map_m3 (R.zero, a) (R.zero, b) (R.zero, c))

/-- Reduced projection b |-> b - eps(b) . e onto the augmentation ideal (normalized bar quotient). -/
def redProj {R : CRing} (A : AInfAlg R) (e : A.Carrier) (eps : A.Carrier → R.Carrier)
    (b : A.Carrier) : A.Carrier :=
  A.toRMod.sub b (A.smul (eps b) e)

/-! ### Concrete Witnesses over Z -/

/-- The commutative ring of integers Z. -/
abbrev intCRing : CRing where
  Carrier := Int
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  mul := fun a b => a * b
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

/-- A genuinely non-dg (m_3 != 0) non-unital A-infinity algebra over Z on Z x Z,
with m_1 = 0, m_2 = 0, and m_3(x, y, z) = (0, x.1 * y.1 * z.1). -/
abbrev nonTrivialAInf : AInfAlg intCRing where
  Carrier := Int × Int
  zero := (0, 0)
  add := fun p q => (p.1 + q.1, p.2 + q.2)
  neg := fun p => (-p.1, -p.2)
  smul := fun r p => (r * p.1, r * p.2)
  add_assoc := fun a b c => Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  zero_add := fun a => Prod.ext (Int.zero_add _) (Int.zero_add _)
  add_zero := fun a => Prod.ext (Int.add_zero _) (Int.add_zero _)
  add_left_neg := fun a => Prod.ext (Int.add_left_neg _) (Int.add_left_neg _)
  add_comm := fun a b => Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)
  smul_add := fun r a b => Prod.ext (Int.mul_add _ _ _) (Int.mul_add _ _ _)
  add_smul := fun r s a => Prod.ext (Int.add_mul _ _ _) (Int.add_mul _ _ _)
  mul_smul := fun r s a => Prod.ext (Int.mul_assoc _ _ _) (Int.mul_assoc _ _ _)
  one_smul := fun a => Prod.ext (Int.one_mul _) (Int.one_mul _)
  m1 := fun _ => (0, 0)
  m2 := fun _ _ => (0, 0)
  m3 := fun a b c => (0, a.1 * b.1 * c.1)
  m1_add := fun _ _ => rfl
  m1_smul := fun r _ => Prod.ext (Int.mul_zero r).symm (Int.mul_zero r).symm
  m2_add_left := fun _ _ _ => rfl
  m2_add_right := fun _ _ _ => rfl
  m2_smul_left := fun r _ _ => Prod.ext (Int.mul_zero r).symm (Int.mul_zero r).symm
  m2_smul_right := fun r _ _ => Prod.ext (Int.mul_zero r).symm (Int.mul_zero r).symm
  m3_add_1 := fun a1 a2 b c => Prod.ext rfl (by dsimp only; simp only [Int.add_mul])
  m3_add_2 := fun a b1 b2 c => Prod.ext rfl (by dsimp only; simp only [Int.mul_add, Int.add_mul])
  m3_add_3 := fun a b c1 c2 => Prod.ext rfl (by dsimp only; simp only [Int.mul_add])
  m3_smul_1 := fun r a b c => Prod.ext (Int.mul_zero r).symm (by dsimp only; simp only [Int.mul_assoc])
  m3_smul_2 := fun r a b c => Prod.ext (Int.mul_zero r).symm (by
    dsimp only; rw [← Int.mul_assoc a.1 r, Int.mul_comm a.1 r, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc])
  m3_smul_3 := fun r a b c => Prod.ext (Int.mul_zero r).symm (by
    dsimp only; rw [← Int.mul_assoc (a.1 * b.1) r, Int.mul_comm (a.1 * b.1) r, Int.mul_assoc])
  stasheff1 := fun _ => rfl
  stasheff2 := fun _ _ => rfl
  stasheff3 := fun _ _ _ => Prod.ext (by dsimp only [RMod.sub]; omega) (by dsimp only [RMod.sub]; simp)
  stasheff4 := fun _ _ _ _ => Prod.ext (by dsimp only [RMod.sub]; omega) (by dsimp only [RMod.sub]; simp)

/-- Main Theorem (MO 316087 — Strict Units in A-Infinity Algebras):
1. Automatic uniqueness and m_1(e) = 0: any two m_2-units coincide, and for any
   m_2-unit e in an A-infinity algebra, the n = 2 Stasheff identity forces m_1(e) = 0.
2. Stasheff n = 4 rigidity: for any m_2-unit e in an A-infinity algebra (with m_4 = 0),
   (a) m_3(e, e, e) = 0 is forced automatically;
   (b) vanishing of m_3 on pairs of units (m_3(e, e, x) = 0 and m_3(x, e, e) = 0)
       forces IsStrictHigherUnit A e (m_3 vanishes whenever any single slot is e).
3. Universal unitalization adjunction: for every non-unital A-infinity algebra A
   and augmented strictly unital A-infinity algebra B, restrictToIdeal induces a
   canonical equivalence AugStrictUnitalAInfHom (unitalize A) B ~ AInfHom A (augIdealAInf B).
4. Normalized-bar descent characterization: given an A-infinity algebra A with
   m_2-unit e and R-linear augmentation eps : A -> R with eps(e) = 1, m_3 descends
   to the reduced projection redProj A e eps if and only if IsStrictHigherUnit A e.
5. Non-degenerate positive and negative witnesses over Z:
   (a) Positive witness: unitalize nonTrivialAInf has nonzero m_3^+ while satisfying
       IsStrictHigherUnit on its unit (1, (0, 0)).
   (b) Negative witness: on Z with m_2(a, b) = a * b and m_3(a, b, c) = a * b * c,
       m_3(1, 1, 1) != 0 and the n = 4 Stasheff identity fails at (1, 1, 1, 1). -/
theorem main :
    -- Part 1: Automatic uniqueness of m_2-units and m_1(e) = 0
    (∀ (R : CRing) (A : AInfAlg R) (e1 e2 : A.Carrier),
      IsM2Unit A e1 → IsM2Unit A e2 → e1 = e2) ∧
    (∀ (R : CRing) (A : AInfAlg R) (e : A.Carrier),
      IsM2Unit A e → A.m1 e = A.zero) ∧
    -- Part 2: Stasheff n = 4 rigidity
    (∀ (R : CRing) (A : AInfAlg R) (e : A.Carrier),
      IsM2Unit A e → A.m3 e e e = A.zero) ∧
    (∀ (R : CRing) (A : AInfAlg R) (e : A.Carrier),
      IsM2Unit A e →
      (∀ x, A.m3 e e x = A.zero) → (∀ x, A.m3 x e e = A.zero) →
      IsStrictHigherUnit A e) ∧
    -- Part 3: Universal unitalization adjunction explicitly bound to restrictToIdeal
    (∀ (R : CRing) (A : AInfAlg R) (B : AugStrictUnitalAInf R),
      ∃ e : AugStrictUnitalAInfHom (unitalize A) B ≃ AInfHom A (augIdealAInf B),
        ∀ f, e f = restrictToIdeal A B f) ∧
    -- Part 4: Normalized-bar descent characterization
    (∀ (R : CRing) (A : AInfAlg R) (e : A.Carrier) (eps : A.Carrier → R.Carrier),
      eps e = R.one →
      ((∀ a b c, A.m3 (redProj A e eps a) (redProj A e eps b) (redProj A e eps c) = A.m3 a b c) ↔
        IsStrictHigherUnit A e)) ∧
    -- Part 5: Positive and negative witnesses over Z
    (((unitalize nonTrivialAInf).m3 ((0 : Int), ((1 : Int), (0 : Int))) ((0 : Int), ((1 : Int), (0 : Int))) ((0 : Int), ((1 : Int), (0 : Int))) ≠ (unitalize nonTrivialAInf).zero ∧
      IsStrictHigherUnit (unitalize nonTrivialAInf).toAInfAlg (unitalize nonTrivialAInf).unit) ∧
     (¬ (∀ a b c d : Int,
          (a * b * c) * d + a * (b * c * d) =
            ((a * b) * c * d - a * (b * c) * d) + a * b * (c * d)))) := by
  sorry

end OMA.S_mo_316087
