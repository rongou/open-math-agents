import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 495342 - Intersection of Lattices over a Non-Discrete Valuation Ring

Source: https://mathoverflow.net/questions/495342

Over a non-archimedean valued field F with non-discrete valuation ring O,
must the intersection of a descending chain of O-lattices in F^2 containing
a fixed lattice M (equivalently, the intersection of all lattices containing
a bounded O-module X with M <= X <= F^2) be finitely generated over O?

We formalize the negative resolution:
1. General criterion: for any valued field K admitting elements x n with
   v(x 0) = -1, x (n + 1)^2 = x n, and non-convergent partial sums
   s n = sum_{i < n} x i, the descending chain of lattices
   L n = O*(0, x n) + O*(1, s n) contains a fixed lattice M and is bounded,
   its intersection I equals the intersection of all lattices containing I,
   yet I is not finitely generated over O (and hence not a lattice).
2. Concrete negative witness: existence of a non-discrete valued field K
   realizing the criterion (built via dyadic Puiseux rational functions).
3. Concrete positive witness: existence of a non-trivially discretely valued
   field K and a bounded descending chain of lattices containing M whose
   intersection is a finitely generated lattice.
-/

namespace OMA.S_mo_495342

/-- Order relation on Option Rat where none represents +infty = v(0). -/
def leVal : Option Rat → Option Rat → Prop
  | _, none => True
  | none, some _ => False
  | some a, some b => a ≤ b

/-- Minimum of two valuation values in Option Rat (with none = +infty). -/
def minVal : Option Rat → Option Rat → Option Rat
  | none, y => y
  | x, none => x
  | some a, some b => some (min a b)

/-- Addition of valuation values in Option Rat (with none = +infty). -/
def addVal : Option Rat → Option Rat → Option Rat
  | some a, some b => some (a + b)
  | _, _ => none

/-- A non-archimedean valued field with value group contained in Q. -/
structure ValuedField where
  F : Type
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one
  v : F → Option Rat
  v_zero : v zero = none
  v_eq_none_iff : ∀ a, v a = none ↔ a = zero
  v_mul : ∀ a b, v (mul a b) = addVal (v a) (v b)
  v_add_ge : ∀ a b, leVal (minVal (v a) (v b)) (v (add a b))

/-- Valuation ring O = {a : F | 0 <= v(a)}. -/
def inValRing (K : ValuedField) (a : K.F) : Prop :=
  leVal (some 0) (K.v a)

/-- 2-dimensional vector space F^2. -/
abbrev Vec2 (K : ValuedField) : Type := K.F × K.F

/-- Scalar multiplication on F^2. -/
def smul2 (K : ValuedField) (c : K.F) (w : Vec2 K) : Vec2 K :=
  (K.mul c w.1, K.mul c w.2)

/-- Vector addition on F^2. -/
def add2 (K : ValuedField) (u w : Vec2 K) : Vec2 K :=
  (K.add u.1 w.1, K.add u.2 w.2)

/-- Linear combination of a finite list of vectors in F^2. -/
def linComb (K : ValuedField) : (gens : List (Vec2 K)) → (Fin gens.length → K.F) → Vec2 K
  | [], _ => (K.zero, K.zero)
  | g :: gs, c =>
    add2 K (smul2 K (c ⟨0, Nat.zero_lt_succ gs.length⟩) g)
      (linComb K gs (fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

/-- Membership in the O-span of a finite list of vectors in F^2. -/
def InOSpan (K : ValuedField) (gens : List (Vec2 K)) (w : Vec2 K) : Prop :=
  ∃ c : Fin gens.length → K.F, (∀ i, inValRing K (c i)) ∧ w = linComb K gens c

/-- Spanning F^2 as an F-vector space. -/
def SpansF2 (K : ValuedField) (gens : List (Vec2 K)) : Prop :=
  ∀ w : Vec2 K, ∃ c : Fin gens.length → K.F, w = linComb K gens c

/-- A subset L <= F^2 is an O-lattice iff it is the O-span of a finite F-spanning list. -/
def IsLattice (K : ValuedField) (L : Vec2 K → Prop) : Prop :=
  ∃ gens : List (Vec2 K), SpansF2 K gens ∧ ∀ w, L w ↔ InOSpan K gens w

/-- A subset X <= F^2 is a finitely generated O-module. -/
def IsFinitelyGeneratedOModule (K : ValuedField) (X : Vec2 K → Prop) : Prop :=
  ∃ gens : List (Vec2 K), ∀ w, X w ↔ InOSpan K gens w

/-- A subset X <= F^2 is bounded iff it is contained in some O-lattice. -/
def IsBounded (K : ValuedField) (X : Vec2 K → Prop) : Prop :=
  ∃ B : Vec2 K → Prop, IsLattice K B ∧ ∀ w, X w → B w

/-- Partial sum in K.F: sum_{i < n} f i. -/
def sumK (K : ValuedField) : Nat → (Nat → K.F) → K.F
  | 0, _ => K.zero
  | n + 1, f => K.add (sumK K n f) (f n)

/-- Power in K.F. -/
def powK (K : ValuedField) (a : K.F) : Nat → K.F
  | 0 => K.one
  | n + 1 => K.mul (powK K a n) a

/-- The descending chain L_n = O*(0, x n) + O*(1, sum_{i<n} x i). -/
def chainLattice (K : ValuedField) (x : Nat → K.F) (n : Nat) (w : Vec2 K) : Prop :=
  InOSpan K [(K.zero, x n), (K.one, sumK K n x)] w

/-- The contained base lattice M = O*(x 0^{-1}, 0) + O*(0, 1). -/
def baseLattice (K : ValuedField) (x : Nat → K.F) (w : Vec2 K) : Prop :=
  InOSpan K [(K.inv (x 0), K.zero), (K.zero, K.one)] w

/-- Intersection of all L_n for n : Nat. -/
def chainIntersection (K : ValuedField) (x : Nat → K.F) (w : Vec2 K) : Prop :=
  ∀ n : Nat, chainLattice K x n w

/-- Hypotheses on (K, x) producing a non-finitely-generated lattice intersection. -/
structure CounterexampleData (K : ValuedField) where
  x : Nat → K.F
  x0_ne : x 0 ≠ K.zero
  v_x0 : K.v (x 0) = some (-1)
  x_sq : ∀ n, K.mul (x (n + 1)) (x (n + 1)) = x n
  no_limit : ¬ ∃ y : K.F, ∀ n : Nat,
    leVal (K.v (x n)) (K.v (K.add y (K.neg (sumK K n x))))

/-- Main formalization of MathOverflow 495342:
1. General negative theorem for any (K, x) satisfying CounterexampleData.
2. Concrete negative witness: existence of a non-discrete valued field K
   and CounterexampleData K where the bounded intersection is not finitely generated.
3. Concrete positive witness: existence of a non-trivially discretely valued
   field K where a bounded descending chain of lattices containing M has a
   finitely generated lattice intersection. -/
theorem main :
    (∀ (K : ValuedField) (D : CounterexampleData K),
      IsLattice K (baseLattice K D.x) ∧
      (∀ n, IsLattice K (chainLattice K D.x n)) ∧
      (∀ n w, chainLattice K D.x (n + 1) w → chainLattice K D.x n w) ∧
      (∀ w, baseLattice K D.x w → chainIntersection K D.x w) ∧
      IsBounded K (chainIntersection K D.x) ∧
      (∀ w, chainIntersection K D.x w ↔
        ∀ L, IsLattice K L → (∀ u, chainIntersection K D.x u → L u) → L w) ∧
      ¬ IsFinitelyGeneratedOModule K (chainIntersection K D.x) ∧
      ¬ IsLattice K (chainIntersection K D.x)) ∧
    (∃ (K : ValuedField) (D : CounterexampleData K),
      ¬ IsFinitelyGeneratedOModule K (chainIntersection K D.x) ∧
      ¬ IsLattice K (chainIntersection K D.x)) ∧
    (∃ (K : ValuedField) (u : K.F),
      (∀ a, a ≠ K.zero → ∃ k : Int, K.v a = some k) ∧
      u ≠ K.zero ∧ K.v u = some 1 ∧
      let M := fun w : Vec2 K => InOSpan K [(powK K u 2, K.zero), (K.zero, powK K u 2)] w
      let L := fun (n : Nat) (w : Vec2 K) =>
        InOSpan K [(K.one, K.zero), (K.zero, powK K u (min n 2))] w
      let I := fun w : Vec2 K => ∀ n : Nat, L n w
      IsLattice K M ∧
      (∀ n, IsLattice K (L n)) ∧
      (∀ n w, L (n + 1) w → L n w) ∧
      (∀ w, M w → I w) ∧
      IsBounded K I ∧
      IsFinitelyGeneratedOModule K I ∧
      IsLattice K I) := by
  sorry

end OMA.S_mo_495342
