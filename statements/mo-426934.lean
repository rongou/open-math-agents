import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_426934

/-!
# Homology of Blow-Ups of Projective Space P^n (MO-426934)

Given two blow-ups `M_1` and `M_2` of `P^n` at finite collections of points and linear
subspaces with the same rational homology, must `M_1` and `M_2` be homeomorphic?

No. We formalize the complete negative answer:
1. General blow-up Betti duality: for every `n >= 3` and every `0 <= d <= n - 2`, blowing up
   `P^n` along a `d`-dimensional linear subspace `P^d` and blowing up `P^n` along a
   `(n - 2 - d)`-dimensional linear subspace `P^{n - 2 - d}` produce identical Betti numbers
   in every degree `k` (hence isomorphic rational homology in every degree).
2. In particular, for `n = 3`, `M_1 = Bl_p(P^3)` (blow-up at a point) and `M_2 = Bl_L(P^3)`
   (blow-up along a line) share the exact Betti vector `(1, 0, 2, 0, 2, 0, 1, 0, ...)`.
3. Over every integral domain `R` (including `Z`, `Q`, `R`, `C`), the graded cohomology rings
   `H*(Bl_p(P^3); R)` and `H*(Bl_L(P^3); R)` are commutative unital associative rings satisfying
   Poincare duality on `H^2 x H^4 -> H^6`, with cubic intersection forms
   `(a H + b E)^3 = a^3 + b^3` on `Bl_p(P^3)` versus
   `(a H + b E)^3 = (a + b)^2 (a - 2 b)` on `Bl_L(P^3)`.
4. Obstruction to homeomorphism: in `H^2(Bl_L(P^3); R)`, the nonzero class `u = H - E` satisfies
   `u^2 = 0`, whereas in `H^2(Bl_p(P^3); R)`, `u^2 = 0` forces `u = 0`. Consequently, no graded
   ring isomorphism `H*(Bl_p(P^3); R) ~ H*(Bl_L(P^3); R)` exists over any integral domain `R`,
   so `Bl_p(P^3)` and `Bl_L(P^3)` are homologous yet not homeomorphic.
-/

/-- Betti number `b_k(P^d)` of complex projective space `P^d` in real homological degree `k`. -/
def projBetti (d k : Nat) : Nat :=
  if k % 2 = 0 ∧ k / 2 ≤ d then 1 else 0

/-- Single blow-up Betti number update along a smooth linear subspace `P^d` in `P^n`:
    `b_k(Bl_{P^d} X) = b_k(X) + sum_{j=1}^{n - d - 1} b_{k - 2j}(P^d)`. -/
def blowupBettiStep (n d : Nat) (b : Nat → Nat) (k : Nat) : Nat :=
  b k + (List.range (n - d - 1)).foldl
    (fun acc t => acc + if 2 * (t + 1) ≤ k then projBetti d (k - 2 * (t + 1)) else 0) 0

/-- Betti number `b_k` of `P^n` after a sequence of blow-ups along linear subspaces of dimensions
    given by `dims`. -/
def blowupSeqBetti (n : Nat) (dims : List Nat) (k : Nat) : Nat :=
  (dims.foldl (fun b d => blowupBettiStep n d b) (projBetti n)) k

/-- A commutative integral domain (nontrivial commutative unital ring with no zero divisors). -/
structure IntDomainS where
  R : Type
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  eq_zero_or_eq_zero : ∀ a b, mul a b = zero → a = zero ∨ b = zero

/-- Cube of an element in an integral domain. -/
def cube (R : IntDomainS) (a : R.R) : R.R :=
  R.mul a (R.mul a a)

/-- Underlying graded module `H^0 (+) H^2 (+) H^4 (+) H^6` of rank `(1, 2, 2, 1)` over `R`. -/
structure Graded6 (A : Type) where
  c0 : A
  c2a : A
  c2b : A
  c4a : A
  c4b : A
  c6 : A

/-- Zero element of `Graded6 R.R`. -/
def zero6 (R : IntDomainS) : Graded6 R.R :=
  ⟨R.zero, R.zero, R.zero, R.zero, R.zero, R.zero⟩

/-- Unit element `1 in H^0` of `Graded6 R.R`. -/
def one6 (R : IntDomainS) : Graded6 R.R :=
  ⟨R.one, R.zero, R.zero, R.zero, R.zero, R.zero⟩

/-- Degree-2 class `a H + b E` in `Graded6 R.R`. -/
def deg2 (R : IntDomainS) (a b : R.R) : Graded6 R.R :=
  ⟨R.zero, a, b, R.zero, R.zero, R.zero⟩

/-- Pointwise addition on `Graded6 R.R`. -/
def add6 (R : IntDomainS) (x y : Graded6 R.R) : Graded6 R.R :=
  ⟨R.add x.c0 y.c0, R.add x.c2a y.c2a, R.add x.c2b y.c2b,
   R.add x.c4a y.c4a, R.add x.c4b y.c4b, R.add x.c6 y.c6⟩

/-- Predicate for homogeneous elements of degree 2. -/
def IsDeg2 (R : IntDomainS) (x : Graded6 R.R) : Prop :=
  x.c0 = R.zero ∧ x.c4a = R.zero ∧ x.c4b = R.zero ∧ x.c6 = R.zero

/-- Predicate for homogeneous elements of degree 4. -/
def IsDeg4 (R : IntDomainS) (x : Graded6 R.R) : Prop :=
  x.c0 = R.zero ∧ x.c2a = R.zero ∧ x.c2b = R.zero ∧ x.c6 = R.zero

/-- Cup product on `H*(Bl_p(P^3); R)` in the basis `(1; H, E; H^2, E^2; pt)`,
    where `H * E = 0`, `H^3 = pt`, `E^3 = pt`. -/
def mulBlPt (R : IntDomainS) (x y : Graded6 R.R) : Graded6 R.R :=
  ⟨R.mul x.c0 y.c0,
   R.add (R.mul x.c0 y.c2a) (R.mul x.c2a y.c0),
   R.add (R.mul x.c0 y.c2b) (R.mul x.c2b y.c0),
   R.add (R.add (R.mul x.c0 y.c4a) (R.mul x.c2a y.c2a)) (R.mul x.c4a y.c0),
   R.add (R.add (R.mul x.c0 y.c4b) (R.mul x.c2b y.c2b)) (R.mul x.c4b y.c0),
   R.add
     (R.add (R.mul x.c0 y.c6) (R.mul x.c6 y.c0))
     (R.add
       (R.add (R.mul x.c2a y.c4a) (R.mul x.c4a y.c2a))
       (R.add (R.mul x.c2b y.c4b) (R.mul x.c4b y.c2b)))⟩

/-- Cup product on `H*(Bl_L(P^3); R)` in the basis `(1; H, E; H^2, f; pt)` where `f = H * E`,
    `E^2 = 2 f - H^2`, `H^3 = pt`, `H * f = 0`, `E * H^2 = 0`, `E * f = -pt`. -/
def mulBlLine (R : IntDomainS) (x y : Graded6 R.R) : Graded6 R.R :=
  ⟨R.mul x.c0 y.c0,
   R.add (R.mul x.c0 y.c2a) (R.mul x.c2a y.c0),
   R.add (R.mul x.c0 y.c2b) (R.mul x.c2b y.c0),
   R.add
     (R.add (R.mul x.c0 y.c4a) (R.mul x.c4a y.c0))
     (R.add (R.mul x.c2a y.c2a) (R.neg (R.mul x.c2b y.c2b))),
   R.add
     (R.add (R.mul x.c0 y.c4b) (R.mul x.c4b y.c0))
     (R.add
       (R.add (R.mul x.c2a y.c2b) (R.mul x.c2b y.c2a))
       (R.add (R.mul x.c2b y.c2b) (R.mul x.c2b y.c2b))),
   R.add
     (R.add (R.mul x.c0 y.c6) (R.mul x.c6 y.c0))
     (R.add
       (R.add (R.mul x.c2a y.c4a) (R.mul x.c4a y.c2a))
       (R.neg (R.add (R.mul x.c2b y.c4b) (R.mul x.c4b y.c2b))))⟩

/-- Graded ring isomorphism between `H*(Bl_p(P^3); R)` and `H*(Bl_L(P^3); R)`. -/
structure GradedCohomIso (R : IntDomainS) where
  toFun : Graded6 R.R → Graded6 R.R
  invFun : Graded6 R.R → Graded6 R.R
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_zero : toFun (zero6 R) = zero6 R
  map_one : toFun (one6 R) = one6 R
  map_add : ∀ x y, toFun (add6 R x y) = add6 R (toFun x) (toFun y)
  map_mul : ∀ x y, toFun (mulBlPt R x y) = mulBlLine R (toFun x) (toFun y)
  map_deg2 : ∀ x, IsDeg2 R x → IsDeg2 R (toFun x)
  inv_deg2 : ∀ y, IsDeg2 R y → IsDeg2 R (invFun y)

/-- Main theorem for MO-426934. -/
theorem main :
    (∀ n d k : Nat, 3 ≤ n → d ≤ n - 2 →
      blowupSeqBetti n [d] k = blowupSeqBetti n [n - 2 - d] k) ∧
    (blowupSeqBetti 3 [0] 0 = 1 ∧
     blowupSeqBetti 3 [0] 2 = 2 ∧
     blowupSeqBetti 3 [0] 4 = 2 ∧
     blowupSeqBetti 3 [0] 6 = 1 ∧
     ∀ k : Nat, blowupSeqBetti 3 [0] k = blowupSeqBetti 3 [1] k) ∧
    (∀ R : IntDomainS,
      (∀ x y z, mulBlPt R (mulBlPt R x y) z = mulBlPt R x (mulBlPt R y z)) ∧
      (∀ x y, mulBlPt R x y = mulBlPt R y x) ∧
      (∀ x, mulBlPt R x (one6 R) = x) ∧
      (∀ x y z, mulBlPt R x (add6 R y z) = add6 R (mulBlPt R x y) (mulBlPt R x z)) ∧
      (∀ x y z, mulBlLine R (mulBlLine R x y) z = mulBlLine R x (mulBlLine R y z)) ∧
      (∀ x y, mulBlLine R x y = mulBlLine R y x) ∧
      (∀ x, mulBlLine R x (one6 R) = x) ∧
      (∀ x y z, mulBlLine R x (add6 R y z) = add6 R (mulBlLine R x y) (mulBlLine R x z)) ∧
      (∀ x, IsDeg2 R x → (∀ y, IsDeg4 R y → (mulBlPt R x y).c6 = R.zero) → x = zero6 R) ∧
      (∀ x, IsDeg2 R x → (∀ y, IsDeg4 R y → (mulBlLine R x y).c6 = R.zero) → x = zero6 R)) ∧
    (∀ (R : IntDomainS) (a b : R.R),
      (mulBlPt R (deg2 R a b) (mulBlPt R (deg2 R a b) (deg2 R a b))).c6 =
        R.add (cube R a) (cube R b) ∧
      (mulBlLine R (deg2 R a b) (mulBlLine R (deg2 R a b) (deg2 R a b))).c6 =
        R.mul (R.mul (R.add a b) (R.add a b)) (R.add a (R.neg (R.add b b)))) ∧
    (∀ R : IntDomainS,
      (∃ u, IsDeg2 R u ∧ u ≠ zero6 R ∧ mulBlLine R u u = zero6 R) ∧
      (∀ u, IsDeg2 R u → mulBlPt R u u = zero6 R → u = zero6 R) ∧
      IsEmpty (GradedCohomIso R)) ∧
    (∃ R : IntDomainS, IsEmpty (GradedCohomIso R)) := by
  sorry

end OMA.S_mo_426934
