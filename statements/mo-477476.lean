/-
Copyright 2026 Open Math Agents.
Formalization of MathOverflow 477476:
Isolated vs. infinite solutions of multivariate quadratic polynomial systems,
and the exact reduction from Maximum Independent Set to quadratic systems.
Source: https://mathoverflow.net/questions/477476
-/

import Mathlib.Init

namespace OMA.S_mo_477476

/-- Concrete commutative integral domain of characteristic zero. -/
structure CharZeroDomain where
  Carrier : Type
  add : Carrier → Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  zero : Carrier
  one : Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z : Carrier, add (add x y) z = add x (add y z)
  zero_add : ∀ x : Carrier, add zero x = x
  add_zero : ∀ x : Carrier, add x zero = x
  add_left_neg : ∀ x : Carrier, add (neg x) x = zero
  add_comm : ∀ x y : Carrier, add x y = add y x
  mul_assoc : ∀ x y z : Carrier, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x : Carrier, mul one x = x
  mul_one : ∀ x : Carrier, mul x one = x
  mul_comm : ∀ x y : Carrier, mul x y = mul y x
  left_distrib : ∀ x y z : Carrier, mul x (add y z) = add (mul x y) (mul x z)
  one_ne_zero : one ≠ zero
  mul_eq_zero : ∀ x y : Carrier, mul x y = zero → x = zero ∨ y = zero
  natCast_injective : ∀ m n : Nat,
    Nat.rec (motive := fun _ => Carrier) zero (fun _ acc => add acc one) m =
    Nat.rec (motive := fun _ => Carrier) zero (fun _ acc => add acc one) n → m = n

/-- Subtraction in a characteristic-zero integral domain. -/
def sub (R : CharZeroDomain) (x y : R.Carrier) : R.Carrier :=
  R.add x (R.neg y)

/-- Canonical embedding of natural numbers into a characteristic-zero integral domain. -/
def natCast (R : CharZeroDomain) : Nat → R.Carrier :=
  Nat.rec (motive := fun _ => R.Carrier) R.zero (fun _ acc => R.add acc R.one)

/-- Concrete characteristic-zero integral domain on the integers. -/
def intDomain : CharZeroDomain where
  Carrier := Int
  add := Int.add
  mul := Int.mul
  zero := 0
  one := 1
  neg := Int.neg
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
  one_ne_zero := by decide
  mul_eq_zero := fun x y h => Int.mul_eq_zero.mp h
  natCast_injective := by
    have hrec : ∀ k : Nat,
        Nat.rec (motive := fun _ => Int) (0 : Int) (fun _ acc => Int.add acc 1) k = (k : Int) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        show Int.add (Nat.rec (motive := fun _ => Int) (0 : Int) (fun _ acc => Int.add acc 1) k) 1 =
          ((k + 1 : Nat) : Int)
        rw [ih]
        change (k : Int) + 1 = ((k + 1 : Nat) : Int)
        omega
    intro m n h
    rw [hrec m, hrec n] at h
    omega

/-- Finite sum of a vector indexed by Fin n in a domain R. -/
def sumFin (R : CharZeroDomain) : {n : Nat} → (Fin n → R.Carrier) → R.Carrier
  | 0, _ => R.zero
  | _ + 1, f => R.add (sumFin R (fun i => f i.castSucc)) (f (Fin.last _))

/-- Multivariate quadratic polynomial in n variables over R:
    sum_{i,j} quad i j * x_i * x_j + sum_j lin j * x_j + const. -/
structure QuadPoly (n : Nat) (R : CharZeroDomain) where
  quad : Fin n → Fin n → R.Carrier
  lin : Fin n → R.Carrier
  const : R.Carrier

/-- Concrete evaluation of a multivariate quadratic polynomial at x : Fin n -> R.Carrier. -/
def evalQuad {n : Nat} {R : CharZeroDomain} (p : QuadPoly n R)
    (x : Fin n → R.Carrier) : R.Carrier :=
  R.add
    (R.add
      (sumFin R (fun i => sumFin R (fun j => R.mul (p.quad i j) (R.mul (x i) (x j)))))
      (sumFin R (fun j => R.mul (p.lin j) (x j))))
    p.const

/-- A point x is a solution of a system of quadratic polynomials when every equation vanishes. -/
def IsSolution {n : Nat} {R : CharZeroDomain} (sys : List (QuadPoly n R))
    (x : Fin n → R.Carrier) : Prop :=
  ∀ p, p ∈ sys → evalQuad p x = R.zero

/-- Concrete finite simple graph on n vertices. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  loopless : ∀ u : Fin n, adj u u = false

/-- A Boolean vertex subset S is an independent set of G if no two adjacent vertices are both in S. -/
def IsIndependentSet {n : Nat} (G : SimpleGraph n) (S : Fin n → Bool) : Prop :=
  ∀ u v : Fin n, G.adj u v = true → S u = false ∨ S v = false

/-- Cardinality of a Boolean subset of Fin n. -/
def setSize : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, S => setSize (fun i => S i.castSucc) + if S (Fin.last _) then 1 else 0

/-- 0-1 indicator vector in R^n associated to a Boolean vertex subset. -/
def indicator {n : Nat} (R : CharZeroDomain) (S : Fin n → Bool) : Fin n → R.Carrier :=
  fun i => if S i then R.one else R.zero

/-- Explicit enumeration of all elements of Fin n. -/
def allFin : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => (allFin n).map Fin.castSucc ++ [Fin.last n]

/-- Vertex integrality quadratic equation x_i * (x_i - 1) = x_i^2 - x_i = 0. -/
def vertexQuadPoly {n : Nat} (R : CharZeroDomain) (i : Fin n) : QuadPoly n R where
  quad a b := if a = i ∧ b = i then R.one else R.zero
  lin j := if j = i then R.neg R.one else R.zero
  const := R.zero

/-- Edge independence quadratic equation x_u * x_v = 0. -/
def edgeQuadPoly {n : Nat} (R : CharZeroDomain) (u v : Fin n) : QuadPoly n R where
  quad a b := if a = u ∧ b = v then R.one else R.zero
  lin _ := R.zero
  const := R.zero

/-- Independent-set size equation sum_i x_i - k = 0. -/
def sizeQuadPoly {n : Nat} (R : CharZeroDomain) (k : Nat) : QuadPoly n R where
  quad _ _ := R.zero
  lin _ := R.one
  const := R.neg (natCast R k)

/-- The Maximum Independent Set quadratic system from MathOverflow 477476:
    x_i(x_i - 1) = 0 for all vertices i, x_u x_v = 0 for all edges (u,v), and sum_i x_i = k. -/
def misQuadSystem {n : Nat} (R : CharZeroDomain) (G : SimpleGraph n) (k : Nat) :
    List (QuadPoly n R) :=
  (allFin n).map (vertexQuadPoly R) ++
  (allFin n).flatMap (fun u => ((allFin n).filter (fun v => G.adj u v)).map (edgeQuadPoly R u)) ++
  [sizeQuadPoly R k]

/-- One equation of the specific n x n quadratic family from the question:
    sum_j a_{ij} x_i x_j + sum_j b_{ij} x_j + 1 = 0. -/
def diagFamilyEq {n : Nat} (R : CharZeroDomain)
    (a b : Fin n → Fin n → R.Carrier) (i : Fin n) : QuadPoly n R where
  quad r c := if r = i then a i c else R.zero
  lin j := b i j
  const := R.one

/-- The n-equation system of the question's specific quadratic family. -/
def diagFamilySystem {n : Nat} (R : CharZeroDomain)
    (a b : Fin n → Fin n → R.Carrier) : List (QuadPoly n R) :=
  (allFin n).map (diagFamilyEq R a b)

/-- Quadratic coefficients for the isolated-point 2x2 witness (x_0 - 1)^2 = 0, (x_1 - 1)^2 = 0. -/
def isolatedA (R : CharZeroDomain) : Fin 2 → Fin 2 → R.Carrier :=
  fun i j => if i = j then R.one else R.zero

/-- Linear coefficients for the isolated-point 2x2 witness (x_0 - 1)^2 = 0, (x_1 - 1)^2 = 0. -/
def isolatedB (R : CharZeroDomain) : Fin 2 → Fin 2 → R.Carrier :=
  fun i j => if i = j then R.neg (R.add R.one R.one) else R.zero

/-- Quadratic coefficients for the shared-component 2x2 witness (x_0 - 1)(x_1 - 1) = 0. -/
def sharedCompA (R : CharZeroDomain) : Fin 2 → Fin 2 → R.Carrier :=
  fun i j => if i = j then R.zero else R.one

/-- Linear coefficients for the shared-component 2x2 witness (x_0 - 1)(x_1 - 1) = 0. -/
def sharedCompB (R : CharZeroDomain) : Fin 2 → Fin 2 → R.Carrier :=
  fun _ _ => R.neg R.one

/-- Concrete 3-vertex path graph P_3 with edges 0-1 and 1-2. -/
def path3 : SimpleGraph 3 where
  adj u v :=
    (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 0) ||
    (u.val == 1 && v.val == 2) || (u.val == 2 && v.val == 1)
  symm := by decide
  loopless := by decide

/-- Main theorem for MathOverflow 477476:
    1. Exact correspondence between solutions of misQuadSystem R G k over any
       characteristic-zero integral domain R and independent sets of G of size k.
    2. Distinct solutions of misQuadSystem R G k are unit-separated (isolated points).
    3. In the question's n x n quadratic family, isolatedA/isolatedB has the unique
       isolated solution (1, 1), whereas sharedCompA/sharedCompB has an infinite
       affine line of solutions sharing the irreducible component x_0 = 1.
    4. Concretely on intDomain and the path graph path3, size-2 has a solution
       while size-3 has no solution. -/
theorem main :
    (∀ (R : CharZeroDomain) (n : Nat) (G : SimpleGraph n) (k : Nat),
      (∀ x : Fin n → R.Carrier,
        IsSolution (misQuadSystem R G k) x →
        ∃ S : Fin n → Bool, IsIndependentSet G S ∧ setSize S = k ∧ x = indicator R S) ∧
      (∀ S : Fin n → Bool,
        IsIndependentSet G S → setSize S = k →
        IsSolution (misQuadSystem R G k) (indicator R S)) ∧
      (∀ S₁ S₂ : Fin n → Bool, indicator R S₁ = indicator R S₂ → S₁ = S₂)) ∧
    (∀ (R : CharZeroDomain) (n : Nat) (G : SimpleGraph n) (k : Nat)
       (x y : Fin n → R.Carrier),
      IsSolution (misQuadSystem R G k) x →
      IsSolution (misQuadSystem R G k) y →
      x ≠ y →
      ∃ i : Fin n, sub R (x i) (y i) = R.one ∨ sub R (y i) (x i) = R.one) ∧
    (∀ (R : CharZeroDomain) (x : Fin 2 → R.Carrier),
      IsSolution (diagFamilySystem R (isolatedA R) (isolatedB R)) x ↔
      (x ⟨0, by decide⟩ = R.one ∧ x ⟨1, by decide⟩ = R.one)) ∧
    (∀ (R : CharZeroDomain),
      let line : Nat → Fin 2 → R.Carrier :=
        fun t i => if i = ⟨0, by decide⟩ then R.one else natCast R t
      (∀ t : Nat,
        IsSolution (diagFamilySystem R (sharedCompA R) (sharedCompB R)) (line t)) ∧
      (∀ t₁ t₂ : Nat, line t₁ = line t₂ → t₁ = t₂)) ∧
    ((∃ x : Fin 3 → intDomain.Carrier, IsSolution (misQuadSystem intDomain path3 2) x) ∧
     (¬ ∃ x : Fin 3 → intDomain.Carrier, IsSolution (misQuadSystem intDomain path3 3) x)) := by
  sorry

end OMA.S_mo_477476
