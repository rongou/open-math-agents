import Mathlib.Init

namespace OMA.S_mo_45903

-- ============================================================================
-- Part 1: Skew-Polynomial Ring Q = Z_{-1}[x_0, ..., x_{n-1}] and Exact Center
-- ============================================================================

/-- Finite Nat sum sum_{i < n} f i. -/
def sumFinNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFinNat n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Number of inversions sum_{i > j} a i * b j for multiplying monomials
    x^a * x^b in the quantum (-1)-polynomial ring Q = k_{-1}[x_0, ..., x_{n-1}]. -/
def skewExp (n : Nat) (a b : Fin n → Nat) : Nat :=
  sumFinNat n (fun i => sumFinNat n (fun j => if j.val < i.val then a i * b j else 0))

/-- Commutation sign (-1)^(skewExp n a b) in Z. -/
def skewSign (n : Nat) (a b : Fin n → Nat) : Int :=
  if skewExp n a b % 2 = 0 then 1 else -1

/-- Basis vector delta_j : Fin n -> Nat (representing generator x_j). -/
def basisExp (n : Nat) (j : Fin n) : Fin n → Nat :=
  fun i => if i = j then 1 else 0

/-- A monomial x^e is central in Q = k_{-1}[x_0, ..., x_{n-1}] (char k != 2)
    iff x^e * x^b = x^b * x^e for every monomial x^b. -/
def IsCentralMonomial (n : Nat) (e : Fin n → Nat) : Prop :=
  ∀ b : Fin n → Nat, skewSign n e b = skewSign n b e

/-- The all-ones exponent vector (1, ..., 1) representing z = x_0 x_1 ... x_{n-1}. -/
def allOnesExp (n : Nat) : Fin n → Nat :=
  fun _ => 1

-- ============================================================================
-- Part 2: n = 2 Fiber Algebras Q_{(a1, a2)} = k<x1, x2> / (x1^2 - a1, x2^2 - a2,
--         x1 x2 + x2 x1), Matrix Representation on a1 a2 != 0, Degeneration
--         on Coordinate Axes, and Prime Splitting
-- ============================================================================

/-- Elements of the 4-dimensional fiber algebra Q_{(a1, a2)} over Z
    with basis (1, x1, x2, x1 x2). -/
structure FiberQ2 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int

/-- Multiplication in Q_{(a1, a2)} with x1^2 = a1, x2^2 = a2, x1 x2 = -x2 x1. -/
def fiberMul (a1 a2 : Int) (p q : FiberQ2) : FiberQ2 where
  c0 := p.c0 * q.c0 + a1 * p.c1 * q.c1 + a2 * p.c2 * q.c2 - a1 * a2 * p.c3 * q.c3
  c1 := p.c0 * q.c1 + p.c1 * q.c0 - a2 * p.c2 * q.c3 + a2 * p.c3 * q.c2
  c2 := p.c0 * q.c2 + p.c2 * q.c0 + a1 * p.c1 * q.c3 - a1 * p.c3 * q.c1
  c3 := p.c0 * q.c3 + p.c3 * q.c0 + p.c1 * q.c2 - p.c2 * q.c1

/-- 2 x 2 integer matrices. -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int

def mat2Mul (M N : Mat2) : Mat2 where
  a := M.a * N.a + M.b * N.c
  b := M.a * N.b + M.b * N.d
  c := M.c * N.a + M.d * N.c
  d := M.c * N.b + M.d * N.d

/-- Explicit algebra map FiberQ2(s^2, a2) -> M_2(Z) sending
    1 -> I, x1 -> diag(s, -s), x2 -> [[0, a2], [1, 0]], x1 x2 -> [[0, s a2], [-s, 0]]. -/
def fiberToMat2 (s a2 : Int) (p : FiberQ2) : Mat2 where
  a := p.c0 + s * p.c1
  b := a2 * p.c2 + s * a2 * p.c3
  c := p.c2 - s * p.c3
  d := p.c0 - s * p.c1

/-- The 2-dimensional subspace I = span{x1, x1 x2} in FiberQ2. -/
def InNilpIdeal (p : FiberQ2) : Prop :=
  p.c0 = 0 ∧ p.c2 = 0

/-- The two characters pi_+, pi_- : FiberQ2(0, t^2) -> Z splitting over the
    coordinate axis a1 = 0, a2 = t^2 (sending x1 -> 0, x2 -> plus or minus t). -/
def axisChar (sign t : Int) (p : FiberQ2) : Int :=
  p.c0 + sign * t * p.c2

-- ============================================================================
-- Part 3: Homogeneous Polynomials, Euler Identity, and Logarithmic Jacobian
--         Criterion (u_i * df/du_i = 0)
-- ============================================================================

/-- Finite integer sum sum_{i < n} f i. -/
def sumFinInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFinInt n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Integer power x^k. -/
def intPow (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => intPow x k * x

/-- Product prod_{i < n} f i in Z. -/
def prodFinInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 1
  | n + 1, f => prodFinInt n (fun i => f i.castSucc) * f ⟨n, Nat.lt_succ_self n⟩

/-- Evaluate a monomial u^e at a : Fin n -> Int. -/
def evalMonom (n : Nat) (e : Fin n → Nat) (a : Fin n → Int) : Int :=
  prodFinInt n (fun i => intPow (a i) (e i))

/-- Evaluate the partial derivative d(u^e)/du_j at a : Fin n -> Int. -/
def evalDerivMonom (n : Nat) (e : Fin n → Nat) (j : Fin n) (a : Fin n → Int) : Int :=
  if e j = 0 then 0
  else Int.ofNat (e j) * evalMonom n (fun i => if i = j then e i - 1 else e i) a

/-- A polynomial in n variables represented as a list of (coeff, exponent) terms. -/
abbrev HomPoly (n : Nat) := List (Int × (Fin n → Nat))

/-- Predicate that every term of P has total degree d. -/
def IsHomogeneous (n d : Nat) (P : HomPoly n) : Prop :=
  ∀ t ∈ P, sumFinNat n t.2 = d

/-- Evaluate P at a : Fin n -> Int. -/
def evalPoly (n : Nat) (P : HomPoly n) (a : Fin n → Int) : Int :=
  match P with
  | [] => 0
  | (c, e) :: rest => c * evalMonom n e a + evalPoly n rest a

/-- Evaluate the j-th partial derivative dP/du_j at a : Fin n -> Int. -/
def evalDerivPoly (n : Nat) (P : HomPoly n) (j : Fin n) (a : Fin n → Int) : Int :=
  match P with
  | [] => 0
  | (c, e) :: rest => c * evalDerivMonom n e j a + evalDerivPoly n rest j a

/-- Concrete degree-1 homogeneous polynomials in u_1, u_2:
    polySum = u_1 + u_2 (smooth & transverse to coordinate axes)
    polyAxis = u_1 (tangent to the coordinate axis u_1 = 0). -/
def polySum2 : HomPoly 2 :=
  [(1, basisExp 2 ⟨0, by omega⟩), (1, basisExp 2 ⟨1, by omega⟩)]

def polyAxis2 : HomPoly 2 :=
  [(1, basisExp 2 ⟨0, by omega⟩)]

-- ============================================================================
-- Main Theorem
-- ============================================================================

/-- Complete formalization of MO-45903 (Quantum polynomial rings Q = k_{-1}[x_1,...,x_n],
    center, fiber algebras, prime splitting, and logarithmic Jacobian criterion):
    (1) [Exact Center of Q = k_{-1}[x_0,...,x_{n-1}]]:
        (1a) Associativity cocycle for skewSign.
        (1b) For even n, a monomial x^e is central iff all exponents e_i are even
             (so Z(Q) = k[u_0,...,u_{n-1}]).
        (1c) For odd n, a monomial x^e is central iff all e_i have the same parity
             (so z = x_0...x_{n-1} is ALSO central, with z^2 = (-1)^(n(n-1)/2) u_0...u_{n-1}).
    (2) [n = 2 Fiber Algebras Q_{(a1,a2)} & Prime Splitting over Spec Z(Q)]:
        (2a) fiberToMat2 s a2 : FiberQ2(s^2, a2) -> M_2(Z) is a ring homomorphism,
             and is injective whenever s != 0 and a2 != 0 (Azumaya / matrix locus).
        (2b) On the coordinate axis a1 = 0, InNilpIdeal is a nonzero two-sided ideal
             with square zero (non-semisimple degeneration), and for a2 = t^2 (t != 0),
             axisChar 1 t and axisChar (-1) t are two distinct ring homomorphisms
             FiberQ2(0, t^2) -> Z (splitting of Spec(Q) -> Spec(Z(Q)) over u_1 = 0).
    (3) [Logarithmic Jacobian Criterion (u_i df/du_i) & Stratum Transversality]:
        (3a) Euler's identity: for any homogeneous P of degree d >= 1,
             sum_i a_i * (dP/du_i)(a) = d * P(a).
        (3b) Exact stratum-transversality equivalence: for homogeneous P of degree d >= 1,
             (forall i, a_i * (dP/du_i)(a) = 0) <->
             (P(a) = 0 /\ forall i, a_i != 0 -> (dP/du_i)(a) = 0).
        (3c) Sharp contrast on P^1_{-1}: polySum2 = u_1 + u_2 has only (0,0) as common
             zero of (u_i df/du_i), whereas polyAxis2 = u_1 has nonzero common zero (0,1). -/
theorem main :
    ((∀ (n : Nat) (a b c : Fin n → Nat),
        skewSign n a b * skewSign n (fun i => a i + b i) c =
        skewSign n b c * skewSign n a (fun i => b i + c i)) ∧
     (∀ (n : Nat) (e : Fin n → Nat),
        n % 2 = 0 → (IsCentralMonomial n e ↔ ∀ i : Fin n, e i % 2 = 0)) ∧
     (∀ (n : Nat) (e : Fin n → Nat),
        n % 2 = 1 →
        (IsCentralMonomial n e ↔
          (∀ i : Fin n, e i % 2 = 0) ∨ (∀ i : Fin n, e i % 2 = 1))) ∧
     (∀ n : Nat, n % 2 = 1 → IsCentralMonomial n (allOnesExp n))) ∧
    ((∀ (s a2 : Int) (p q : FiberQ2),
        fiberToMat2 s a2 (fiberMul (s * s) a2 p q) =
        mat2Mul (fiberToMat2 s a2 p) (fiberToMat2 s a2 q)) ∧
     (∀ (s a2 : Int), s ≠ 0 → a2 ≠ 0 →
        ∀ p q : FiberQ2, fiberToMat2 s a2 p = fiberToMat2 s a2 q → p = q) ∧
     (∀ (a2 : Int),
        (∃ p : FiberQ2, InNilpIdeal p ∧ p ≠ ⟨0, 0, 0, 0⟩) ∧
        (∀ p q : FiberQ2, InNilpIdeal p → InNilpIdeal (fiberMul 0 a2 p q)) ∧
        (∀ p q : FiberQ2, InNilpIdeal q → InNilpIdeal (fiberMul 0 a2 p q)) ∧
        (∀ p q : FiberQ2, InNilpIdeal p → InNilpIdeal q → fiberMul 0 a2 p q = ⟨0, 0, 0, 0⟩)) ∧
     (∀ (t : Int), t ≠ 0 →
        (∀ p q : FiberQ2, axisChar 1 t (fiberMul 0 (t * t) p q) =
          axisChar 1 t p * axisChar 1 t q) ∧
        (∀ p q : FiberQ2, axisChar (-1) t (fiberMul 0 (t * t) p q) =
          axisChar (-1) t p * axisChar (-1) t q) ∧
        axisChar 1 t ⟨0, 0, 1, 0⟩ ≠ axisChar (-1) t ⟨0, 0, 1, 0⟩)) ∧
    ((∀ (n d : Nat) (P : HomPoly n) (a : Fin n → Int),
        IsHomogeneous n d P →
        sumFinInt n (fun i => a i * evalDerivPoly n P i a) = Int.ofNat d * evalPoly n P a) ∧
     (∀ (n d : Nat) (P : HomPoly n) (a : Fin n → Int),
        d ≥ 1 → IsHomogeneous n d P →
        ((∀ i : Fin n, a i * evalDerivPoly n P i a = 0) ↔
         (evalPoly n P a = 0 ∧ ∀ i : Fin n, a i ≠ 0 → evalDerivPoly n P i a = 0))) ∧
     (IsHomogeneous 2 1 polySum2 ∧
      (∀ a : Fin 2 → Int,
        (∀ i : Fin 2, a i * evalDerivPoly 2 polySum2 i a = 0) → ∀ i : Fin 2, a i = 0)) ∧
     (IsHomogeneous 2 1 polyAxis2 ∧
      ∃ a : Fin 2 → Int,
        (∀ i : Fin 2, a i * evalDerivPoly 2 polyAxis2 i a = 0) ∧ a ⟨1, by omega⟩ ≠ 0)) := by
  sorry

end OMA.S_mo_45903
