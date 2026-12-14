import Mathlib.Logic.Equiv.Defs

/-!
# MO-240061: Partial Formality of A-infinity Structures

Formalizes minimal N-graded strictly unital A-infinity algebras (truncated at m_3,
with m_1 = 0 and m_k = 0 for k >= 4), their A-infinity quasi-isomorphisms and formality,
and resolves MathOverflow 240061:
1. Formality characterization via Hochschild 3-coboundaries:
   - Every Hochschild 3-coboundary delta_HH(g) satisfies the Stasheff n=4 cocycle law.
   - A minimal A-infinity algebra E is formal iff m_3 is a Hochschild 3-coboundary.
2. Negative answer to MO-240061 via an explicit strictly unital 5-dimensional
   Z-algebra E = Z*1 + Z*eps + Z*x + Z*y + Z*z in degrees (0, 0, 1, 3, 3) with
   m_3(eps, x, y) = z != 0:
   - m_3 vanishes on E^{0,1,2} (all inputs of degree <= 2),
   - m_3 vanishes on E^{>= 1} (all inputs of degree >= 1),
   - yet E is NOT formal (not A-infinity quasi-isomorphic to any formal algebra).
3. Positive generation obstruction:
   - Whenever E satisfies both partial formality hypotheses, m_3(a, b, c) = 0 for all
     a in E^0, b in E^1, and c in the span of m_2(E^1, E^2) (and symmetrically for
     a in the span of m_2(E^2, E^1), b in E^1, c in E^0).
-/

namespace OMA.S_mo_240061

/-- Koszul sign action (-1)^p * x on an abelian group operation. -/
def signAct {A : Type} (neg : A → A) (p : Nat) (x : A) : A :=
  if p % 2 = 0 then x else neg x

/-- A minimal N-graded strictly unital A-infinity algebra with m_1 = 0 and m_k = 0 (k >= 4). -/
structure MinimalAInfAlg where
  A : Type
  zero : A
  add : A → A → A
  neg : A → A
  one : A
  isHom : Nat → A → Prop
  m2 : A → A → A
  m3 : A → A → A → A
  add_assoc : ∀ x y z : A, add (add x y) z = add x (add y z)
  add_comm : ∀ x y : A, add x y = add y x
  zero_add : ∀ x : A, add zero x = x
  add_neg : ∀ x : A, add x (neg x) = zero
  hom_zero : ∀ n : Nat, isHom n zero
  hom_add : ∀ n : Nat, ∀ x y : A, isHom n x → isHom n y → isHom n (add x y)
  hom_neg : ∀ n : Nat, ∀ x : A, isHom n x → isHom n (neg x)
  hom_one : isHom 0 one
  m2_add_left : ∀ x y z : A, m2 (add x y) z = add (m2 x z) (m2 y z)
  m2_add_right : ∀ x y z : A, m2 x (add y z) = add (m2 x y) (m2 x z)
  m2_assoc : ∀ x y z : A, m2 (m2 x y) z = m2 x (m2 y z)
  m2_one_left : ∀ x : A, m2 one x = x
  m2_one_right : ∀ x : A, m2 x one = x
  m2_hom : ∀ p q : Nat, ∀ x y : A, isHom p x → isHom q y → isHom (p + q) (m2 x y)
  m3_add_1 : ∀ x1 x2 y z : A, m3 (add x1 x2) y z = add (m3 x1 y z) (m3 x2 y z)
  m3_add_2 : ∀ x y1 y2 z : A, m3 x (add y1 y2) z = add (m3 x y1 z) (m3 x y2 z)
  m3_add_3 : ∀ x y z1 z2 : A, m3 x y (add z1 z2) = add (m3 x y z1) (m3 x y z2)
  m3_one_1 : ∀ y z : A, m3 one y z = zero
  m3_one_2 : ∀ x z : A, m3 x one z = zero
  m3_one_3 : ∀ x y : A, m3 x y one = zero
  m3_hom : ∀ p q r : Nat, ∀ x y z : A,
    isHom p x → isHom q y → isHom r z → p + q + r ≥ 1 →
    isHom (p + q + r - 1) (m3 x y z)
  m3_deg0 : ∀ x y z : A, isHom 0 x → isHom 0 y → isHom 0 z → m3 x y z = zero
  /-- Stasheff n=4 identity (Hochschild 3-cocycle law for m_3). -/
  stasheff4 : ∀ p : Nat, ∀ a b c d : A, isHom p a →
    add (m2 (m3 a b c) d) (signAct neg p (m2 a (m3 b c d))) =
    add (add (m3 (m2 a b) c d) (neg (m3 a (m2 b c) d))) (m3 a b (m2 c d))
  /-- Stasheff n=5 identity (m_3 o m_3 = 0 when m_k = 0 for k >= 4). -/
  stasheff5 : ∀ p q : Nat, ∀ a b c d e : A, isHom p a → isHom q b →
    add (add (m3 (m3 a b c) d e)
             (signAct neg p (m3 a (m3 b c d) e)))
        (signAct neg (p + q) (m3 a b (m3 c d e))) = zero

/-- Subtraction in a minimal A-infinity algebra. -/
def MinimalAInfAlg.sub (E : MinimalAInfAlg) (x y : E.A) : E.A :=
  E.add x (E.neg y)

/-- A degree -1 biadditive map g : E x E -> E (a Hochschild 2-cochain of degree -1). -/
structure DegNeg1Map (E : MinimalAInfAlg) where
  toFun : E.A → E.A → E.A
  map_add_left : ∀ x1 x2 y : E.A, toFun (E.add x1 x2) y = E.add (toFun x1 y) (toFun x2 y)
  map_add_right : ∀ x y1 y2 : E.A, toFun x (E.add y1 y2) = E.add (toFun x y1) (toFun x y2)
  map_hom : ∀ p q : Nat, ∀ x y : E.A,
    E.isHom p x → E.isHom q y → p + q ≥ 1 → E.isHom (p + q - 1) (toFun x y)
  map_deg0 : ∀ x y : E.A, E.isHom 0 x → E.isHom 0 y → toFun x y = E.zero

/-- Hochschild coboundary delta_HH(g) of a degree -1 2-cochain g. -/
def deltaHH (E : MinimalAInfAlg) (g : DegNeg1Map E) (p : Nat) (a b c : E.A) : E.A :=
  E.add
    (E.add
      (E.sub (signAct E.neg p (E.m2 a (g.toFun b c))) (g.toFun (E.m2 a b) c))
      (g.toFun a (E.m2 b c)))
    (E.neg (E.m2 (g.toFun a b) c))

/-- An A-infinity quasi-isomorphism between minimal A-infinity algebras (f_1 is a graded
    bijection with explicit inverse, and f_2 has degree -1). -/
structure AInfQuasiIso (E B : MinimalAInfAlg) where
  f1 : E.A ≃ B.A
  f2 : E.A → E.A → B.A
  f1_add : ∀ x y : E.A, f1 (E.add x y) = B.add (f1 x) (f1 y)
  f1_hom : ∀ n : Nat, ∀ x : E.A, E.isHom n x → B.isHom n (f1 x)
  f1_inv_hom : ∀ n : Nat, ∀ y : B.A, B.isHom n y → E.isHom n (f1.symm y)
  f2_add_left : ∀ x1 x2 y : E.A, f2 (E.add x1 x2) y = B.add (f2 x1 y) (f2 x2 y)
  f2_add_right : ∀ x y1 y2 : E.A, f2 x (E.add y1 y2) = B.add (f2 x y1) (f2 x y2)
  f2_hom : ∀ p q : Nat, ∀ x y : E.A,
    E.isHom p x → E.isHom q y → p + q ≥ 1 → B.isHom (p + q - 1) (f2 x y)
  f2_deg0 : ∀ x y : E.A, E.isHom 0 x → E.isHom 0 y → f2 x y = B.zero
  map_m2 : ∀ x y : E.A, f1 (E.m2 x y) = B.m2 (f1 x) (f1 y)
  map_m3 : ∀ p : Nat, ∀ a b c : E.A, E.isHom p a →
    B.add (B.add (f1 (E.m3 a b c)) (f2 (E.m2 a b) c)) (B.neg (f2 a (E.m2 b c))) =
    B.add (B.add (B.m3 (f1 a) (f1 b) (f1 c))
                 (signAct B.neg p (B.m2 (f1 a) (f2 b c))))
          (B.neg (B.m2 (f2 a b) (f1 c)))

/-- A minimal A-infinity algebra E is formal if it is A-infinity quasi-isomorphic to a
    minimal A-infinity algebra B with vanishing higher multiplication B.m3 = 0. -/
def IsFormal (E : MinimalAInfAlg) : Prop :=
  ∃ B : MinimalAInfAlg, (∀ a b c : B.A, B.m3 a b c = B.zero) ∧ Nonempty (AInfQuasiIso E B)

/-- Partial formality hypothesis (1): m_3 vanishes on degrees {0, 1, 2}. -/
def VanishesOnDeg012 (E : MinimalAInfAlg) : Prop :=
  ∀ p q r : Nat, p ≤ 2 → q ≤ 2 → r ≤ 2 →
    ∀ a b c : E.A, E.isHom p a → E.isHom q b → E.isHom r c → E.m3 a b c = E.zero

/-- Partial formality hypothesis (2): m_3 vanishes on the subalgebra E^{>= 1}. -/
def VanishesOnPosDeg (E : MinimalAInfAlg) : Prop :=
  ∀ p q r : Nat, 1 ≤ p → 1 ≤ q → 1 ≤ r →
    ∀ a b c : E.A, E.isHom p a → E.isHom q b → E.isHom r c → E.m3 a b c = E.zero

/-- Additive span of products m_2(u, v) with u in degree p and v in degree q. -/
inductive GenByMul (E : MinimalAInfAlg) (p q : Nat) : E.A → Prop
  | zero : GenByMul E p q E.zero
  | prod (u v : E.A) (hu : E.isHom p u) (hv : E.isHom q v) : GenByMul E p q (E.m2 u v)
  | add {x y : E.A} (hx : GenByMul E p q x) (hy : GenByMul E p q y) :
      GenByMul E p q (E.add x y)

/-- Main theorem for MO-240061:
    1. Hochschild 3-coboundary cocycle law and exact formality criterion IsFormal E <->
       m_3 = delta_HH(g) for some degree -1 2-cochain g.
    2. Explicit counterexample refuting partial formality => formality: there exists a
       strictly unital minimal A-infinity algebra E satisfying both VanishesOnDeg012 E
       and VanishesOnPosDeg E, with m_3(a_0, a_1, a_3) != 0 in degree 3, that is NOT
       formal; together with a formal algebra satisfying both hypotheses.
    3. Positive generation obstruction: under VanishesOnDeg012 and VanishesOnPosDeg,
       m_3(a, b, c) = 0 whenever (a, b, c) has degrees (0, 1, 3) with c in span m_2(E^1, E^2),
       or degrees (3, 1, 0) with a in span m_2(E^2, E^1). -/
theorem main :
    (∀ (E : MinimalAInfAlg) (g : DegNeg1Map E) (p q : Nat) (a b c d : E.A),
      E.isHom p a → E.isHom q b →
      E.add (E.m2 (deltaHH E g p a b c) d) (signAct E.neg p (E.m2 a (deltaHH E g q b c d))) =
      E.add (E.add (deltaHH E g (p + q) (E.m2 a b) c d)
                   (E.neg (deltaHH E g p a (E.m2 b c) d)))
            (deltaHH E g p a b (E.m2 c d))) ∧
    (∀ E : MinimalAInfAlg,
      IsFormal E ↔
        ∃ g : DegNeg1Map E, ∀ p : Nat, ∀ a b c : E.A,
          E.isHom p a → E.m3 a b c = deltaHH E g p a b c) ∧
    (∃ E : MinimalAInfAlg,
      VanishesOnDeg012 E ∧
      VanishesOnPosDeg E ∧
      (∃ a b c : E.A, E.isHom 0 a ∧ E.isHom 1 b ∧ E.isHom 3 c ∧ E.m3 a b c ≠ E.zero) ∧
      ¬ IsFormal E) ∧
    (∃ E : MinimalAInfAlg,
      VanishesOnDeg012 E ∧ VanishesOnPosDeg E ∧ IsFormal E) ∧
    (∀ E : MinimalAInfAlg, VanishesOnDeg012 E → VanishesOnPosDeg E →
      (∀ a b c : E.A, E.isHom 0 a → E.isHom 1 b → GenByMul E 1 2 c → E.m3 a b c = E.zero) ∧
      (∀ a b c : E.A, GenByMul E 2 1 a → E.isHom 1 b → E.isHom 0 c → E.m3 a b c = E.zero)) := by
  sorry

end OMA.S_mo_240061
