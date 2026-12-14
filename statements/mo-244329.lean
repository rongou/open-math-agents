import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace OMA.S_mo_244329

/-!
# Moduli of Hyperelliptic Curves: Odd vs. Even Genus (MO 244329 / Harris-Morrison Ex. 2.3)

Formalization of the exact algebraic mechanism distinguishing odd and even genus
for the moduli of hyperelliptic curves H_g:

1. Hyperelliptic curves in weighted projective space P(1, 1, g + 1):
   Every binary form f of degree 2g + 2 over a field k (char k != 2) defines
   a hyperelliptic curve C_f : y^2 = f(x, z) in P(1, 1, g + 1). Its defining
   equation is invariant under the weighted scaling (x, z, y) |-> (tx, tz, t^(g+1) y),
   and every such curve admits the hyperelliptic involution iota(x, z, y) = (x, z, -y)
   of order 2, which acts nontrivially on every non-Weierstrass point (y != 0) —
   explaining why no strict universal family (representing the moduli functor)
   exists over any open subset of H_g for any g >= 2.
2. Canonical SL_2(k)-action and the odd vs. even genus dichotomy for descent to PGL_2:
   - The central element -I_2 in SL_2(k) = ker(SL_2 -> PGL_2) acts trivially on
     every binary form of degree 2g + 2 (for all g).
   - For ODD genus g (so g + 1 is even), -I_2 acts trivially in P(1, 1, g + 1)
     on every point (x, z, y), so the canonical SL_2(k)-action on the tautological
     family factors through PGL_2(k) = SL_2(k) / {+I_2, -I_2} (yielding a tautological
     family over the open locus of H_g with no extra automorphisms).
   - For EVEN genus g (so g + 1 is odd), -I_2 acts as the nontrivial hyperelliptic
     involution iota in P(1, 1, g + 1), NOT as the identity on any non-Weierstrass
     point.
3. Perfectness of SL_2(k) and impossibility of twisting away the even-genus obstruction:
   Over any field k with 2 != 0 and 3 != 0, every multiplicative character
   chi : SL_2(k) -> k (chi(AB) = chi(A)chi(B), chi(I_2) = 1) is identically 1
   on SL_2(k) (in particular chi(-I_2) = 1). Consequently, for EVEN genus g,
   NO character-twisted SL_2(k)-linearization (x, z, y) |-> (A(x, z), chi(A) y)
   can make -I_2 act trivially in P(1, 1, g + 1): every such lift still induces
   the nontrivial involution iota on every non-Weierstrass point.
-/

/-- Evaluation of a binary form of degree 2g + 2 with coefficients f : Fin (2g + 3) -> k
    at homogeneous coordinates (x, z) in k x k. -/
def evalBinaryForm {k : Type} [CommRing k] (g : ℕ) (f : Fin (2 * g + 3) → k) (p : k × k) : k :=
  ∑ i : Fin (2 * g + 3), f i * p.1 ^ i.val * p.2 ^ (2 * g + 2 - i.val)

/-- Weighted projective equivalence in P(1, 1, g + 1) on triples (x, z, y) in k^3. -/
def WProjEq {k : Type} [CommRing k] (g : ℕ) (p q : k × k × k) : Prop :=
  ∃ t : k, t ≠ 0 ∧ q.1 = t * p.1 ∧ q.2.1 = t * p.2.1 ∧ q.2.2 = t ^ (g + 1) * p.2.2

/-- A point (x, z, y) lies on the hyperelliptic curve C_f : y^2 = f(x, z)
    in weighted projective space P(1, 1, g + 1). -/
def OnHyperellCurve {k : Type} [CommRing k] (g : ℕ) (f : Fin (2 * g + 3) → k)
    (p : k × k × k) : Prop :=
  (p.1 ≠ 0 ∨ p.2.1 ≠ 0) ∧ p.2.2 ^ 2 = evalBinaryForm g f (p.1, p.2.1)

/-- The hyperelliptic involution iota(x, z, y) = (x, z, -y). -/
def hyperellInv {k : Type} [CommRing k] (p : k × k × k) : k × k × k :=
  (p.1, p.2.1, -p.2.2)

/-- Explicit 2x2 matrices over k. -/
structure Mat2 (k : Type) where
  a : k
  b : k
  c : k
  d : k

/-- Predicate that a 2x2 matrix lies in SL_2(k). -/
def IsSL2 {k : Type} [CommRing k] (A : Mat2 k) : Prop :=
  A.a * A.d - A.b * A.c = 1

/-- Matrix multiplication on 2x2 matrices. -/
def mat2Mul {k : Type} [CommRing k] (A B : Mat2 k) : Mat2 k :=
  ⟨A.a * B.a + A.b * B.c, A.a * B.b + A.b * B.d,
   A.c * B.a + A.d * B.c, A.c * B.b + A.d * B.d⟩

/-- Identity matrix I_2. -/
def mat2One (k : Type) [CommRing k] : Mat2 k :=
  ⟨1, 0, 0, 1⟩

/-- Central involution -I_2 in SL_2(k) = ker(SL_2 -> PGL_2). -/
def mat2NegOne (k : Type) [CommRing k] : Mat2 k :=
  ⟨-1, 0, 0, -1⟩

/-- Canonical SL_2(k)-action on weighted coordinates (x, z, y) in P(1, 1, g + 1). -/
def sl2ActWProj {k : Type} [CommRing k] (A : Mat2 k) (p : k × k × k) : k × k × k :=
  (A.a * p.1 + A.b * p.2.1, A.c * p.1 + A.d * p.2.1, p.2.2)

/-- Character-twisted SL_2(k)-linearization (x, z, y) |-> (A(x, z), chi(A) * y). -/
def sl2TwistedAct {k : Type} [CommRing k] (χ : Mat2 k → k) (A : Mat2 k)
    (p : k × k × k) : k × k × k :=
  (A.a * p.1 + A.b * p.2.1, A.c * p.1 + A.d * p.2.1, χ A * p.2.2)

/-- A multiplicative character chi : SL_2(k) -> k. -/
def IsSL2Char {k : Type} [CommRing k] (χ : Mat2 k → k) : Prop :=
  χ (mat2One k) = 1 ∧ ∀ A B : Mat2 k, IsSL2 A → IsSL2 B → χ (mat2Mul A B) = χ A * χ B

/-- Main theorem: odd vs. even genus dichotomy for the moduli of hyperelliptic
    curves H_g (Harris-Morrison Exercise 2.3 / MO 244329). -/
theorem main :
    ∀ (k : Type) [Field k] [DecidableEq k], (2 : k) ≠ 0 →
      -- Part 1: Weighted projective invariance & nontriviality of the hyperelliptic
      -- involution iota for every genus g (blocking a strict universal family)
      (∀ (g : ℕ) (f : Fin (2 * g + 3) → k),
        (∀ p q, WProjEq g p q → OnHyperellCurve g f p → OnHyperellCurve g f q) ∧
        (∀ p, OnHyperellCurve g f p → OnHyperellCurve g f (hyperellInv p)) ∧
        (∀ p : k × k × k, hyperellInv (hyperellInv p) = p) ∧
        (∀ p : k × k × k, (p.1 ≠ 0 ∨ p.2.1 ≠ 0) → p.2.2 ≠ 0 → ¬ WProjEq g p (hyperellInv p))) ∧
      -- Part 2: Central element -I_2 acts trivially on every binary form of degree 2g + 2
      (∀ (g : ℕ) (f : Fin (2 * g + 3) → k) (p : k × k),
        evalBinaryForm g f (-p.1, -p.2) = evalBinaryForm g f p) ∧
      -- Part 3: Exact odd vs. even genus dichotomy for PGL_2-descent of the canonical
      -- SL_2-action on P(1, 1, g + 1)
      (∀ (g : ℕ),
        (Odd g ↔ ∀ p : k × k × k, WProjEq g p (sl2ActWProj (mat2NegOne k) p)) ∧
        (Odd g → ∀ (A : Mat2 k) (p : k × k × k),
          WProjEq g (sl2ActWProj A p) (sl2ActWProj (mat2Mul (mat2NegOne k) A) p)) ∧
        (Even g → ∀ p : k × k × k,
          WProjEq g (hyperellInv p) (sl2ActWProj (mat2NegOne k) p)) ∧
        (Even g → ∀ p : k × k × k, (p.1 ≠ 0 ∨ p.2.1 ≠ 0) → p.2.2 ≠ 0 →
          ¬ WProjEq g p (sl2ActWProj (mat2NegOne k) p))) ∧
      -- Part 4: Perfectness of SL_2(k) (char k != 2, 3) and impossibility of twisting
      -- away the even-genus PGL_2-descent obstruction by any character chi : SL_2(k) -> k^x
      ((3 : k) ≠ 0 →
        (∀ (χ : Mat2 k → k), IsSL2Char χ → ∀ A : Mat2 k, IsSL2 A → χ A = 1) ∧
        (∀ (g : ℕ), Even g → ∀ (χ : Mat2 k → k), IsSL2Char χ →
          ∀ p : k × k × k, (p.1 ≠ 0 ∨ p.2.1 ≠ 0) → p.2.2 ≠ 0 →
            WProjEq g (hyperellInv p) (sl2TwistedAct χ (mat2NegOne k) p) ∧
            ¬ WProjEq g p (sl2TwistedAct χ (mat2NegOne k) p))) := by
  sorry

end OMA.S_mo_244329
