import Mathlib.Init

namespace OMA.S_mo_22448

/-!
# MathOverflow 22448: Degree of pullback of a hyperplane vs. degree of defining polynomials

For a finite morphism `F : X → P^n` from an `m`-dimensional projective variety `X`
defined by coprime homogeneous polynomials of degree `d` (so `F^* H = d H'`),
the projection formula in intersection theory gives the exact universal relation
`deg(F) * deg(F(X)) = d^m * deg(X)`.
In particular:
- for a finite self-map `F : P^m → P^m`, `deg(F) = d^m`;
- for a closed embedding (`deg(F) = 1`), `deg(F(X)) = d^m * deg(X)`;
- for the Segre embedding `P^a × P^b ↪ P^{(a+1)(b+1)-1}`, the cohomology ring
  `Z[h_1, h_2] / (h_1^{a+1}, h_2^{b+1})` yields `deg(σ(P^a × P^b)) = C(a + b, a)`;
- for a rational map `F : P^2 ⇢ P^2` with base points of multiplicities `m_1, ..., m_k`,
  the resolved top self-intersection `d^2 - ∑ m_i^2` drops strictly below `d^2`
  whenever any base point has nonzero multiplicity, illustrated by the birational
  quadratic Cremona involution `[x:y:z] ↦ [yz:xz:xy]` (`2^2 - 3 = 1`).
-/

/-- Abstract graded intersection / Chow ring of an `m`-dimensional projective variety. -/
structure ProjIntersectionRing (m : Nat) where
  /-- Underlying type of cycle classes. -/
  A : Type
  /-- Ring unit (fundamental class `[X]`). -/
  one : A
  /-- Ring multiplication (intersection product). -/
  mul : A → A → A
  /-- Natural-number scalar multiplication `n • α`. -/
  natSmul : Nat → A → A
  /-- Hyperplane divisor class `H`. -/
  H : A
  /-- Degree / top-dimensional integral `∫_X`. -/
  degInt : A → Int
  /-- Left unit law. -/
  one_mul : ∀ x : A, mul one x = x
  /-- Scalar multiplication pulls out on the left of multiplication. -/
  natSmul_mul : ∀ (n : Nat) (x y : A), mul (natSmul n x) y = natSmul n (mul x y)
  /-- Scalar multiplication pulls out on the right of multiplication. -/
  mul_natSmul : ∀ (n : Nat) (x y : A), mul x (natSmul n y) = natSmul n (mul x y)
  /-- Scalar multiplication composes multiplicatively. -/
  natSmul_natSmul : ∀ (a b : Nat) (x : A), natSmul a (natSmul b x) = natSmul (a * b) x
  /-- Degree integral is `Nat`-linear. -/
  degInt_natSmul : ∀ (n : Nat) (x : A), degInt (natSmul n x) = (n : Int) * degInt x

/-- Power of a cycle class in `ProjIntersectionRing`. -/
def ringPow {m : Nat} (R : ProjIntersectionRing m) (x : R.A) : Nat → R.A
  | 0 => R.one
  | k + 1 => R.mul x (ringPow R x k)

/-- Projective degree `deg(X) = ∫_X H^m`. -/
def projDeg {m : Nat} (R : ProjIntersectionRing m) : Int :=
  R.degInt (ringPow R R.H m)

/-- A finite projective morphism `F : X → Y` between `m`-dimensional varieties
with `F^* H_Y = d H_X`, mapping degree `mapDeg`, and projection formula. -/
structure FiniteProjMorphism {m : Nat}
    (X Y : ProjIntersectionRing m) where
  /-- Pullback `F^*` on cycle classes. -/
  pull : Y.A → X.A
  /-- Pushforward `F_*` on cycle classes. -/
  push : X.A → Y.A
  /-- Mapping degree `deg(F) = [K(X) : K(Y)]`. -/
  mapDeg : Nat
  /-- Degree `d` of the defining coprime homogeneous polynomials (`F^* H_Y = d H_X`). -/
  polyDeg : Nat
  /-- `F^*` preserves `1`. -/
  pull_one : pull Y.one = X.one
  /-- `F^*` preserves intersection product. -/
  pull_mul : ∀ y1 y2 : Y.A, pull (Y.mul y1 y2) = X.mul (pull y1) (pull y2)
  /-- `F^* H_Y = d • H_X`. -/
  pull_H : pull Y.H = X.natSmul polyDeg X.H
  /-- `F_* [X] = deg(F) • [Y]`. -/
  push_one : push X.one = Y.natSmul mapDeg Y.one
  /-- Pushforward preserves the degree integral `∫_Y F_* α = ∫_X α`. -/
  degInt_push : ∀ x : X.A, Y.degInt (push x) = X.degInt x
  /-- Projection formula `F_* (α · F^* β) = F_* α · β`. -/
  proj_formula : ∀ (x : X.A) (y : Y.A), push (X.mul x (pull y)) = Y.mul (push x) y

/-- Natural-number power `n ^ k`. -/
def natPow (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => n * natPow n k

/-- Binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Elements of the truncated cohomology ring `A^*(P^a × P^b) = Z[h_1, h_2] / (h_1^{a+1}, h_2^{b+1})`,
represented by their coefficient table `(i, j) ↦ coeff(h_1^i h_2^j)`. -/
abbrev ProdChow (a b : Nat) : Type := Fin (a + 1) → Fin (b + 1) → Int

/-- Finite sum `∑_{t=0}^{n-1} f t` in `Int`. -/
def sumInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f 0 + sumInt n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Unit `1` in `A^*(P^a × P^b)`. -/
def prodOne (a b : Nat) : ProdChow a b :=
  fun i j => if i.val = 0 ∧ j.val = 0 then 1 else 0

/-- Addition in `A^*(P^a × P^b)`. -/
def prodAdd {a b : Nat} (f g : ProdChow a b) : ProdChow a b :=
  fun i j => f i j + g i j

/-- Multiplication by `h_1` in `A^*(P^a × P^b)`. -/
def mulH1 {a b : Nat} (f : ProdChow a b) : ProdChow a b :=
  fun i j =>
    if h : i.val = 0 then 0
    else f ⟨i.val - 1, by omega⟩ j

/-- Multiplication by `h_2` in `A^*(P^a × P^b)`. -/
def mulH2 {a b : Nat} (f : ProdChow a b) : ProdChow a b :=
  fun i j =>
    if h : j.val = 0 then 0
    else f i ⟨j.val - 1, by omega⟩

/-- The `k`-th power `(h_1 + h_2)^k` of the Segre hyperplane class in `A^*(P^a × P^b)`. -/
def segrePow (a b : Nat) : Nat → ProdChow a b
  | 0 => prodOne a b
  | k + 1 => prodAdd (mulH1 (segrePow a b k)) (mulH2 (segrePow a b k))

/-- Top-degree integral `∫_{P^a × P^b}` extracting the coefficient of `h_1^a h_2^b`. -/
def prodDegInt {a b : Nat} (f : ProdChow a b) : Int :=
  f ⟨a, Nat.lt_succ_self a⟩ ⟨b, Nat.lt_succ_self b⟩

/-- Intersection pairing `(d_1 H' - ∑ m_i E_i) · (d_2 H' - ∑ n_i E_i) = d_1 d_2 - ∑ m_i n_i`
on the blowup `Bl_{p_1, ..., p_k}(P^2)`. -/
def blowupPair (k : Nat) (d1 d2 : Int) (m1 m2 : Fin k → Int) : Int :=
  d1 * d2 - sumInt k (fun i => m1 i * m2 i)

/-- Standard quadratic Cremona map `[x : y : z] ↦ [y*z : x*z : x*y]`. -/
def cremonaMap (x y z : Int) : Int × Int × Int :=
  (y * z, x * z, x * y)

/--
Complete formalization of MathOverflow 22448:
1. Universal degree relation for any finite projective morphism `F : X → Y` of
   dimension `m` with `F^* H_Y = d H_X`:
   `deg(F) * deg(Y) = d^m * deg(X)`.
2. Direct consequences:
   - for a finite self-map of `P^m` (`deg(X) = deg(Y) = 1`), `deg(F) = d^m`
     (which equals `d` when `m = 1` and strictly exceeds `d` when `m ≥ 2, d ≥ 2`);
   - for a closed embedding (`deg(F) = 1`), `deg(Y) = d^m * deg(X)`.
3. Exact cohomology-ring computation for the Segre embedding `P^a × P^b ↪ P^{(a+1)(b+1)-1}`:
   `(h_1 + h_2)^k` has `(i, j)`-coefficient `if i + j = k then C(k, i) else 0`,
   so `deg(σ(P^a × P^b)) = ∫ (h_1 + h_2)^{a+b} = C(a + b, a)` (giving `2` on `P^1 × P^1`
   and `6` on `P^2 × P^2`, explaining why `deg(σ) = 1` differs from both the bilinear
   degree `2` and the image degree `C(a + b, a)`).
4. Rational map base-locus excess intersection on `Bl_{p_1, ..., p_k}(P^2)`:
   the self-intersection `blowupPair k d d m m` is always `≤ d^2`, drops strictly
   below `d^2` whenever any base point has nonzero multiplicity, and for the standard
   quadratic Cremona involution `[x:y:z] ↦ [yz:xz:xy]` (`F(F(x,y,z)) = (xyz) • (x,y,z)`),
   the resolved linear system `2 H' - E_1 - E_2 - E_3` has top self-intersection
   `2^2 - 3 = 1 < 2^2 = 4`.
-/
theorem main :
    -- (1) Universal finite-morphism degree formula: deg(F) * deg(Y) = d^m * deg(X)
    (∀ (m : Nat) (X Y : ProjIntersectionRing m) (F : FiniteProjMorphism X Y),
      (F.mapDeg : Int) * projDeg Y = ((natPow F.polyDeg m : Nat) : Int) * projDeg X) ∧
    -- (2a) Finite self-map of P^m: deg(F) = d^m, and d < d^m for m ≥ 2, d ≥ 2
    (∀ (m : Nat) (X Y : ProjIntersectionRing m) (F : FiniteProjMorphism X Y),
      projDeg X = 1 → projDeg Y = 1 →
      F.mapDeg = natPow F.polyDeg m ∧
      (2 ≤ m → 2 ≤ F.polyDeg → F.polyDeg < F.mapDeg)) ∧
    -- (2b) Closed embedding (deg(F) = 1): deg(Y) = d^m * deg(X)
    (∀ (m : Nat) (X Y : ProjIntersectionRing m) (F : FiniteProjMorphism X Y),
      F.mapDeg = 1 →
      projDeg Y = ((natPow F.polyDeg m : Nat) : Int) * projDeg X) ∧
    -- (3a) Exact Segre hyperplane powers in A^*(P^a × P^b)
    (∀ (a b k : Nat) (i : Fin (a + 1)) (j : Fin (b + 1)),
      segrePow a b k i j = if i.val + j.val = k then (binom k i.val : Int) else 0) ∧
    -- (3b) Exact Segre embedding degree deg(σ(P^a × P^b)) = C(a + b, a)
    (∀ a b : Nat,
      prodDegInt (segrePow a b (a + b)) = (binom (a + b) a : Int)) ∧
    -- (3c) Concrete Segre values: P^1 × P^1 has degree 2, P^2 × P^2 has degree 6
    (prodDegInt (segrePow 1 1 2) = 2 ∧ prodDegInt (segrePow 2 2 4) = 6) ∧
    -- (4a) Blowup self-intersection base-locus drop: ≤ d^2, and strictly < d^2 with any base point
    (∀ (k : Nat) (d : Int) (m : Fin k → Int),
      blowupPair k d d m m ≤ d * d ∧
      ((∃ i : Fin k, m i ≠ 0) → blowupPair k d d m m < d * d)) ∧
    -- (4b) Quadratic Cremona involution: projective involution and base-locus drop 2^2 - 3 = 1
    ((∀ x y z : Int,
        let p := cremonaMap x y z
        let q := cremonaMap p.1 p.2.1 p.2.2
        let s := x * y * z
        q.1 = s * x ∧ q.2.1 = s * y ∧ q.2.2 = s * z) ∧
      blowupPair 3 2 2 (fun _ => 1) (fun _ => 1) = 1) := by
  sorry

end OMA.S_mo_22448
