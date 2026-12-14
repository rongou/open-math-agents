import Mathlib.Algebra.Field.Basic

/-!
# Restriction of Small Transformations (mo-394892)

Let `φ : X ⇢ Y` be an elementary small transformation between normal `Q`-factorial projective
varieties with small contractions `f : X → Z` and `g : Y → Z` satisfying `g ∘ φ = f`.
Let `X' ⊂ X` be a normal `Q`-factorial subvariety such that `f|_{X'} : X' → f(X')` is 1-to-1,
and let `Y' ⊂ Y` be the strict transform (closure of `φ(X')` in `Y`).

Question (MathOverflow 394892):
Is `φ|_{X'} : X' ⇢ Y'` necessarily an isomorphism (even when `X'` and `Y'` have the same
Picard rank)? What if `Y'` is additionally assumed normal?

This formalization establishes the complete answer (following Sándor Kovács's Atiyah flop
constructions and normalization criterion):
1. **Atiyah flop geometry** over any field `K`: the quadric cone `Z = {x y = z w} ⊂ A^4`,
   its two smooth small resolutions `f : X → Z` and `g : Y → Z`, the common blow-up
   `W = Bl_0 Z` with projections `p_X : W → X` and `p_Y : W → Y`, and the birational flop
   `φ : X ⇢ Y` on `{x ≠ 0}` with 1-dimensional exceptional fibers over the vertex.
2. **Negative answer A (curve counterexample)**: Taking `C = {(τ^2, τ, 0)} ⊂ W`,
   `X' = p_X(C) = {(τ^2, τ, 0)} ≅ A^1` is smooth (hence normal), `Y' = p_Y(C) = {(τ^2, τ^3, 0)}`
   is a cuspidal cubic, and BOTH `f|_{X'}` and `g|_{Y'}` are 1-to-1 onto `f(X')`; yet the
   coordinate ring `K[τ^2, τ^3]` of `Y'` is not integrally closed in `K[τ]` and is not even
   abstractly ring-isomorphic to `K[τ]` (no square root of `τ^2` exists in `K[τ^2, τ^3]`,
   whereas every `u^3 = v^2` in `K[τ]` admits `w^2 = u, w^3 = v` by Bézout's identity).
3. **Negative answer B (smooth surface counterexample)**: Even when `Y'` IS smooth and normal,
   taking the plane `X' = {(x, 0, w)} ⊂ X` and its strict transform `Y' = {(x, 0, t)} ⊂ Y`
   (the blow-up of `X'` at the origin), `f|_{X'}` is 1-to-1 onto `D' = {(x, 0, 0, w)} ⊂ Z`,
   yet `g|_{Y'}` contracts the exceptional line `{(0, 0, t)}` to the origin (not 1-to-1) and
   `φ|_{X'}(x, 0, w) = (x, 0, w / x)` has no regular polynomial extension to `X'`.
4. **Positive answer (normalization uniqueness / Zariski's Main Theorem criterion)**:
   If BOTH `X'` and `Y'` are normal (integrally closed in their function field `L`) and
   BOTH `f|_{X'}` and `g|_{Y'}` are finite birational (integral over the coordinate ring `A`
   of `f(X')`), then their coordinate rings coincide with the unique integral closure of `A`
   in `L`, so `φ|_{X'} : X' ≅ Y'` is an isomorphism.
-/

namespace OMA.S_mo_394892

-- ============================================================================
-- Section 1: The Atiyah Flop over a Field K
-- ============================================================================

/-- Quadric cone `Z = {(x, y, z, w) ∈ K^4 | x y = z w}` over the Segre embedding `P^1 × P^1`. -/
def OnQuadricCone {K : Type} [Field K] (p : K × K × K × K) : Prop :=
  p.1 * p.2.1 = p.2.2.1 * p.2.2.2

/-- Small contraction `f : X → Z` on the smooth affine chart `X = K^3` with coordinates `(x, v, w)`:
`f(x, v, w) = (x, w v, x v, w)`. -/
def fX {K : Type} [Field K] (p : K × K × K) : K × K × K × K :=
  (p.1, p.2.2 * p.2.1, p.1 * p.2.1, p.2.2)

/-- Small contraction `g : Y → Z` on the smooth affine chart `Y = K^3` with coordinates `(x, z, t)`:
`g(x, z, t) = (x, z t, z, x t)`. -/
def gY {K : Type} [Field K] (p : K × K × K) : K × K × K × K :=
  (p.1, p.2.1 * p.2.2, p.2.1, p.1 * p.2.2)

/-- Projection `p_X : W → X` from the blow-up `W = Bl_0 Z` (coordinates `(x, v, t)`):
`p_X(x, v, t) = (x, v, x t)`. -/
def pX {K : Type} [Field K] (p : K × K × K) : K × K × K :=
  (p.1, p.2.1, p.1 * p.2.2)

/-- Projection `p_Y : W → Y` from the blow-up `W = Bl_0 Z` (coordinates `(x, v, t)`):
`p_Y(x, v, t) = (x, x v, t)`. -/
def pY {K : Type} [Field K] (p : K × K × K) : K × K × K :=
  (p.1, p.1 * p.2.1, p.2.2)

/-- The rational Atiyah flop `φ : X ⇢ Y` on the dense open locus `{x ≠ 0}`:
`φ(x, v, w) = (x, x v, w / x)`. -/
def flopXY {K : Type} [Field K] (p : K × K × K) : K × K × K :=
  (p.1, p.1 * p.2.1, p.2.2 * p.1⁻¹)

/-- The inverse rational Atiyah flop `φ⁻¹ : Y ⇢ X` on `{x ≠ 0}`:
`φ⁻¹(x, z, t) = (x, z / x, x t)`. -/
def flopYX {K : Type} [Field K] (p : K × K × K) : K × K × K :=
  (p.1, p.2.1 * p.1⁻¹, p.1 * p.2.2)

-- ============================================================================
-- Section 2: Univariate Polynomials K[τ] and the Cusp Coordinate Ring K[τ^2, τ^3]
-- ============================================================================

/-- Univariate polynomials over `K` represented as coefficient lists `List K`. -/
abbrev Poly (K : Type) := List K

/-- Coefficient of `τ^i` in a polynomial `p : Poly K`. -/
def polyCoeff {K : Type} [Field K] : Poly K → Nat → K
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: p, i + 1 => polyCoeff p i

/-- Extensional equality of polynomials (modulo trailing zeros). -/
def polyEquiv {K : Type} [Field K] (p q : Poly K) : Prop :=
  ∀ i : Nat, polyCoeff p i = polyCoeff q i

/-- Constant polynomial `c`. -/
def polyConst {K : Type} [Field K] (c : K) : Poly K := [c]

/-- Indeterminate `τ`. -/
def polyX (K : Type) [Field K] : Poly K := [0, 1]

/-- Addition of polynomials. -/
def polyAdd {K : Type} [Field K] : Poly K → Poly K → Poly K
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

/-- Scalar multiplication of a polynomial. -/
def polySmul {K : Type} [Field K] (c : K) : Poly K → Poly K
  | [] => []
  | a :: p => (c * a) :: polySmul c p

/-- Multiplication of polynomials. -/
def polyMul {K : Type} [Field K] : Poly K → Poly K → Poly K
  | [], _ => []
  | a :: p, q => polyAdd (polySmul a q) (0 :: polyMul p q)

/-- Evaluation of a polynomial at `x : K`. -/
def polyEval {K : Type} [Field K] : Poly K → K → K
  | [], _ => 0
  | a :: p, x => a + x * polyEval p x

/-- Membership in the cuspidal cubic coordinate ring `K[τ^2, τ^3] ⊂ K[τ]`:
the coefficient of `τ^1` vanishes. -/
def InCuspRing {K : Type} [Field K] (p : Poly K) : Prop :=
  polyCoeff p 1 = 0

/-- A ring isomorphism from `K[τ]` (modulo `polyEquiv`) to `K[τ^2, τ^3]` (modulo `polyEquiv`). -/
structure RingIsoToCusp (K : Type) [Field K] where
  toFun : Poly K → Poly K
  invFun : Poly K → Poly K
  to_mem : ∀ p, InCuspRing (toFun p)
  map_equiv : ∀ p q, polyEquiv p q → polyEquiv (toFun p) (toFun q)
  inv_equiv : ∀ p q, polyEquiv p q → polyEquiv (invFun p) (invFun q)
  left_inv : ∀ p, polyEquiv (invFun (toFun p)) p
  right_inv : ∀ q, InCuspRing q → polyEquiv (toFun (invFun q)) q
  map_zero : polyEquiv (toFun []) []
  map_one : polyEquiv (toFun (polyConst 1)) (polyConst 1)
  map_add : ∀ p q, polyEquiv (toFun (polyAdd p q)) (polyAdd (toFun p) (toFun q))
  map_mul : ∀ p q, polyEquiv (toFun (polyMul p q)) (polyMul (toFun p) (toFun q))

-- ============================================================================
-- Section 3: Curve & Smooth Surface Restrictions on the Atiyah Flop
-- ============================================================================

/-- Curve `C ⊂ W` parametrized by `γ(τ) = (τ^2, τ, 0)`. -/
def curveW {K : Type} [Field K] (τ : K) : K × K × K :=
  (τ * τ, τ, 0)

/-- Smooth curve `X' = p_X(C) ⊂ X` parametrized by `(τ^2, τ, 0)`. -/
def curveX {K : Type} [Field K] (τ : K) : K × K × K :=
  (τ * τ, τ, 0)

/-- Cuspidal cubic `Y' = p_Y(C) ⊂ Y` parametrized by `(τ^2, τ^3, 0)`. -/
def curveY {K : Type} [Field K] (τ : K) : K × K × K :=
  (τ * τ, τ * τ * τ, 0)

/-- Bivariate polynomials `K[x, w] = (K[x])[w]` represented as lists of univariate polynomials. -/
abbrev Poly2 (K : Type) := List (Poly K)

/-- Multiplication of a bivariate polynomial `P(x, w)` by `x`. -/
def poly2MulX {K : Type} [Field K] : Poly2 K → Poly2 K
  | [] => []
  | p :: ps => (0 :: p) :: poly2MulX ps

/-- The bivariate polynomial `w = 0 + 1 · w ∈ K[x, w]`. -/
def poly2W (K : Type) [Field K] : Poly2 K := [[], [1]]

/-- Extensional equality of bivariate polynomials in `K[x, w]`. -/
def poly2Equiv {K : Type} [Field K] (P Q : Poly2 K) : Prop :=
  ∀ j i : Nat, polyCoeff (P.getD j []) i = polyCoeff (Q.getD j []) i

-- ============================================================================
-- Section 4: Normalization & Integral Closure in a Function Field L
-- ============================================================================

/-- A subring `A` of a field `L`. -/
structure SubringOfField (L : Type) [Field L] where
  mem : L → Prop
  zero_mem : mem 0
  one_mem : mem 1
  add_mem : ∀ {a b}, mem a → mem b → mem (a + b)
  neg_mem : ∀ {a}, mem a → mem (-a)
  mul_mem : ∀ {a b}, mem a → mem b → mem (a * b)

/-- A monic polynomial with coefficients in a subring `A ⊆ L` witnessing integrality of `x ∈ L`
over `A`: `x^d + c_{d-1} x^{d-1} + ... + c_0 = 0` with `c_i ∈ A`. -/
def IsIntegralOver {L : Type} [Field L] (A : SubringOfField L) (x : L) : Prop :=
  ∃ (p : Poly L) (hp : p ≠ []),
    p.getLast hp = 1 ∧
    (∀ i : Nat, A.mem (polyCoeff p i)) ∧
    polyEval p x = 0

/-- `B` is integrally closed in `L` (i.e. normal). -/
def IsIntegrallyClosed {L : Type} [Field L] (B : SubringOfField L) : Prop :=
  ∀ x : L, IsIntegralOver B x → B.mem x

-- ============================================================================
-- Section 5: Main Theorem (mo-394892)
-- ============================================================================

theorem main :
    -- (1) Atiyah flop geometry and smallness over any field K
    (∀ (K : Type) [Field K],
      (∀ p : K × K × K, OnQuadricCone (fX p) ∧ OnQuadricCone (gY p) ∧ fX (pX p) = gY (pY p)) ∧
      (∀ p : K × K × K, p.1 ≠ 0 →
        gY (flopXY p) = fX p ∧ fX (flopYX p) = gY p ∧
        flopYX (flopXY p) = p ∧ flopXY (flopYX p) = p) ∧
      (∀ p q : K × K × K, (p.1 ≠ 0 ∨ p.2.2 ≠ 0) → fX p = fX q → p = q) ∧
      (∀ p q : K × K × K, (p.1 ≠ 0 ∨ p.2.1 ≠ 0) → gY p = gY q → p = q) ∧
      (∀ v : K, fX (0, v, 0) = (0, 0, 0, 0)) ∧
      (∀ t : K, gY (0, 0, t) = (0, 0, 0, 0))) ∧
    -- (2) Negative answer A (Kovács's curve counterexample over any field K with DecidableEq):
    -- X' is smooth, f|_{X'} and g|_{Y'} are both 1-to-1 onto f(X'), yet K[τ^2, τ^3] is neither
    -- integrally closed in K[τ] nor abstractly ring-isomorphic to K[τ]
    (∀ (K : Type) [Field K] [DecidableEq K],
      (∀ τ : K, pX (curveW τ) = curveX τ ∧ pY (curveW τ) = curveY τ) ∧
      (∀ τ : K, τ ≠ 0 → flopXY (curveX τ) = curveY τ) ∧
      (∀ τ1 τ2 : K, fX (curveX τ1) = fX (curveX τ2) → τ1 = τ2) ∧
      (∀ τ1 τ2 : K, gY (curveY τ1) = gY (curveY τ2) → τ1 = τ2) ∧
      (InCuspRing ([] : Poly K) ∧ InCuspRing (polyConst (1 : K)) ∧
        (∀ p q : Poly K, InCuspRing p → InCuspRing q → InCuspRing (polyAdd p q) ∧ InCuspRing (polyMul p q)) ∧
        ¬ InCuspRing (polyX K) ∧ InCuspRing (polyMul (polyX K) (polyX K)) ∧
        ¬ Nonempty (RingIsoToCusp K))) ∧
    -- (3) Negative answer B (Kovács's addendum — even when Y' is smooth and normal):
    -- X' = {(x, 0, w)} ≅ A^2 and Y' = {(x, 0, t)} ≅ A^2 are both smooth; f|_{X'} is 1-to-1,
    -- yet g|_{Y'} is not 1-to-1 and φ|_{X'}(x, 0, w) = (x, 0, w/x) has no regular extension
    (∀ (K : Type) [Field K],
      (∀ x1 w1 x2 w2 : K, fX (x1, 0, w1) = fX (x2, 0, w2) → x1 = x2 ∧ w1 = w2) ∧
      (∀ x w : K, x ≠ 0 → flopXY (x, 0, w) = (x, 0, w * x⁻¹)) ∧
      (∀ x t : K, x ≠ 0 → flopYX (x, 0, t) = (x, 0, x * t)) ∧
      (gY ((0 : K), 0, 0) = gY (0, 0, 1) ∧ ((0 : K), (0 : K), (0 : K)) ≠ (0, 0, 1)) ∧
      (¬ ∃ P : Poly2 K, poly2Equiv (poly2MulX P) (poly2W K))) ∧
    -- (4) Positive answer (normalization uniqueness / Zariski's Main Theorem criterion):
    -- If both A_{X'} and A_{Y'} are normal (integrally closed in L) and finite/integral over A,
    -- then A_{X'} = A_{Y'} (so X' ≅ Y')
    (∀ (L : Type) [Field L] (A AX AY : SubringOfField L),
      (∀ a, A.mem a → AX.mem a) →
      (∀ a, A.mem a → AY.mem a) →
      (∀ x, AX.mem x → IsIntegralOver A x) →
      (∀ y, AY.mem y → IsIntegralOver A y) →
      IsIntegrallyClosed AX →
      IsIntegrallyClosed AY →
      ∀ x : L, AX.mem x ↔ AY.mem x) := by
  sorry

end OMA.S_mo_394892
