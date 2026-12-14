import Mathlib.Logic.Basic

namespace OMA.S_mo_218908

/-- Concrete commutative ring operations on a carrier type R. -/
structure RingData (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R

/-- Commutative ring axioms for dual-number Jacobian computations in any characteristic. -/
def IsCommRing {R : Type} (Rg : RingData R) : Prop :=
  (∀ x y z : R, Rg.add (Rg.add x y) z = Rg.add x (Rg.add y z)) ∧
  (∀ x : R, Rg.add Rg.zero x = x) ∧
  (∀ x : R, Rg.add x Rg.zero = x) ∧
  (∀ x y : R, Rg.add x y = Rg.add y x) ∧
  (∀ x : R, Rg.add x (Rg.neg x) = Rg.zero) ∧
  (∀ x y z : R, Rg.mul (Rg.mul x y) z = Rg.mul x (Rg.mul y z)) ∧
  (∀ x : R, Rg.mul Rg.one x = x) ∧
  (∀ x : R, Rg.mul x Rg.zero = Rg.zero) ∧
  (∀ x y : R, Rg.mul x y = Rg.mul y x) ∧
  (∀ x y z : R, Rg.mul (Rg.add x y) z = Rg.add (Rg.mul x z) (Rg.mul y z))

/-- Multiplication in the dual-numbers ring R[eps] / (eps^2) represented on R x R. -/
def dualMul {R : Type} (Rg : RingData R) (p q : R × R) : R × R :=
  (Rg.mul p.1 q.1, Rg.add (Rg.mul p.1 q.2) (Rg.mul p.2 q.1))

/-- Addition in R[eps] / (eps^2). -/
def dualAdd {R : Type} (Rg : RingData R) (p q : R × R) : R × R :=
  (Rg.add p.1 q.1, Rg.add p.2 q.2)

/-- Negation in R[eps] / (eps^2). -/
def dualNeg {R : Type} (Rg : RingData R) (p : R × R) : R × R :=
  (Rg.neg p.1, Rg.neg p.2)

/-- Quasi-elliptic fibration map f(x, y) = y^2 - x^3 evaluated over R[eps] / (eps^2). -/
def fDual {R : Type} (Rg : RingData R) (x y : R × R) : R × R :=
  dualAdd Rg (dualMul Rg y y) (dualNeg Rg (dualMul Rg x (dualMul Rg x x)))

/-- Quasi-elliptic fibration map f(x, y) = y^2 - x^3 evaluated on R x R. -/
def fMap {R : Type} (Rg : RingData R) (x y : R) : R :=
  Rg.add (Rg.mul y y) (Rg.neg (Rg.mul x (Rg.mul x x)))

/-- Concrete integer ring structure for characteristic-0 generic smoothness contrast. -/
def intRing : RingData Int :=
  ⟨0, 1, (· + ·), (- ·), (· * ·)⟩

/-- Degree-2 coefficient of the cube h(y)^3 in F_3[y], where h : Nat -> Fin 3. -/
def cubeCoeff2F3 (h : Nat → Fin 3) : Fin 3 :=
  let s0 := h 0 * h 0
  let s1 := h 0 * h 1 + h 1 * h 0
  let s2 := h 0 * h 2 + h 1 * h 1 + h 2 * h 0
  s0 * h 2 + s1 * h 1 + s2 * h 0

/-- Degree-3 coefficient of the square h(x)^2 in F_2[x], where h : Nat -> Fin 2. -/
def sqCoeff3F2 (h : Nat → Fin 2) : Fin 2 :=
  h 0 * h 3 + h 1 * h 2 + h 2 * h 1 + h 3 * h 0

/-- Main theorem for mo-218908 (Failure of generic smoothness in characteristic p > 0
    even for smooth total space, dominant morphism, and no purely inseparable factorization):
    1. Characteristic-0 generic smoothness contrast on f(x, y) = y^2 - x^3 over Z:
       (a) the dual-number partial derivatives are (-3 * x^2, 2 * y);
       (b) the Jacobian vanishes iff (x, y) = (0, 0), so over the nonempty Zariski open
           t0 != 0 every point of the fiber f^(-1)(t0) is smooth.
    2. Characteristic-3 quasi-elliptic counterexample f(x, y) = y^2 - x^3 over ANY
       commutative ring R of characteristic 3 (including any algebraically closed field k):
       (a) the exact dual-number partial derivatives are (0, y + y);
       (b) the total space {y^2 - x^3 - t = 0} has Jacobian (0, y + y, -1) != (0, 0, 0)
           everywhere whenever 1 != 0 (smooth total space);
       (c) EVERY fiber over t0 = a^3 has the singular point (-a, 0) where f(-a, 0) = a^3
           and both relative partial derivatives vanish (nowhere smooth!);
       (d) non-factorization through Frobenius: in F_3[y] (x = 0 slice), every cube h(y)^3
           has degree-2 coefficient 0 != 1, so y^2 - x^3 is not a cube.
    3. Characteristic-2 quasi-elliptic counterexample f(x, y) = y^2 - x^3 over ANY
       commutative ring R of characteristic 2 (including any algebraically closed field k):
       (a) the exact dual-number partial derivatives are (-x^2, 0);
       (b) EVERY fiber over t0 = b^2 has the singular point (0, b) where f(0, b) = b^2
           and both relative partial derivatives vanish (nowhere smooth!);
       (c) non-factorization through Frobenius: in F_2[x] (y = 0 slice), every square h(x)^2
           has degree-3 coefficient 0 != 1, so y^2 - x^3 is not a square. -/
theorem main :
    ((∀ x y : Int,
        (fDual intRing (x, 1) (y, 0)).2 = -3 * (x * x) ∧
        (fDual intRing (x, 0) (y, 1)).2 = 2 * y) ∧
      (∀ x y : Int, (-3 * (x * x) = 0 ∧ 2 * y = 0) ↔ (x = 0 ∧ y = 0)) ∧
      (∀ t0 x y : Int, t0 ≠ 0 → fMap intRing x y = t0 →
        ¬ (-3 * (x * x) = 0 ∧ 2 * y = 0))) ∧
    ((∀ {R : Type} (Rg : RingData R),
        IsCommRing Rg → (∀ z : R, Rg.add (Rg.add z z) z = Rg.zero) →
        (∀ x y : R,
          (fDual Rg (x, Rg.one) (y, Rg.zero)).2 = Rg.zero ∧
          (fDual Rg (x, Rg.zero) (y, Rg.one)).2 = Rg.add y y) ∧
        (Rg.one ≠ Rg.zero → Rg.neg Rg.one ≠ Rg.zero) ∧
        (∀ a : R,
          fMap Rg (Rg.neg a) Rg.zero = Rg.mul a (Rg.mul a a) ∧
          (fDual Rg (Rg.neg a, Rg.one) (Rg.zero, Rg.zero)).2 = Rg.zero ∧
          (fDual Rg (Rg.neg a, Rg.zero) (Rg.zero, Rg.one)).2 = Rg.zero)) ∧
      (∀ h : Nat → Fin 3, cubeCoeff2F3 h = 0 ∧ cubeCoeff2F3 h ≠ 1)) ∧
    ((∀ {R : Type} (Rg : RingData R),
        IsCommRing Rg → (∀ z : R, Rg.add z z = Rg.zero) →
        (∀ x y : R,
          (fDual Rg (x, Rg.one) (y, Rg.zero)).2 = Rg.neg (Rg.mul x x) ∧
          (fDual Rg (x, Rg.zero) (y, Rg.one)).2 = Rg.zero) ∧
        (∀ b : R,
          fMap Rg Rg.zero b = Rg.mul b b ∧
          (fDual Rg (Rg.zero, Rg.one) (b, Rg.zero)).2 = Rg.zero ∧
          (fDual Rg (Rg.zero, Rg.zero) (b, Rg.one)).2 = Rg.zero)) ∧
      (∀ h : Nat → Fin 2, sqCoeff3F2 h = 0 ∧ sqCoeff3F2 h ≠ 1)) := by
  sorry

end OMA.S_mo_218908
