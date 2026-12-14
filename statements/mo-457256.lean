import Mathlib.Tactic.Ring

namespace OMA.S_mo_457256

/-- Coefficient data for a conic del Pezzo surface of degree 1 in `F(0, 1, 1)` normalized with
`A(s, t) = t`:
`t x₀² + (P₀ s² + P₁ s t + P₂ t²) x₀ + (R₀ s³ + R₁ s² t + R₂ s t² + R₃ t³) = 0`,
where `Pₖ(x, y) = bₖ x + cₖ y` (degree 1) and `Rₖ(x, y) = dₖ x² + eₖ x y + fₖ y²` (degree 2). -/
structure ConicDelPezzoData (K : Type*) where
  b0 : K
  b1 : K
  b2 : K
  c0 : K
  c1 : K
  c2 : K
  d0 : K
  d1 : K
  d2 : K
  d3 : K
  e0 : K
  e1 : K
  e2 : K
  e3 : K
  f0 : K
  f1 : K
  f2 : K
  f3 : K

section Definitions

variable {K : Type*} [Field K] (D : ConicDelPezzoData K)

/-- Linear forms `P₀, P₁, P₂` in `(x, y)` (coefficients of `s², st, t²` in `B(s,t)x + C(s,t)y`). -/
def P0 (x y : K) : K := D.b0 * x + D.c0 * y
def P1 (x y : K) : K := D.b1 * x + D.c1 * y
def P2 (x y : K) : K := D.b2 * x + D.c2 * y

/-- Quadratic forms `R₀, R₁, R₂, R₃` in `(x, y)` (coefficients of `s³, s²t, st², t³`). -/
def R0 (x y : K) : K := D.d0 * x ^ 2 + D.e0 * x * y + D.f0 * y ^ 2
def R1 (x y : K) : K := D.d1 * x ^ 2 + D.e1 * x * y + D.f1 * y ^ 2
def R2 (x y : K) : K := D.d2 * x ^ 2 + D.e2 * x * y + D.f2 * y ^ 2
def R3 (x y : K) : K := D.d3 * x ^ 2 + D.e3 * x * y + D.f3 * y ^ 2

/-- Bidegree `(1, 2)` defining equation of the conic del Pezzo surface `X ⊂ F(0, 1, 1)`. -/
def conicEq (s t x0 x y : K) : K :=
  t * x0 ^ 2 +
  (P0 D x y * s ^ 2 + P1 D x y * s * t + P2 D x y * t ^ 2) * x0 +
  (R0 D x y * s ^ 3 + R1 D x y * s ^ 2 * t + R2 D x y * s * t ^ 2 + R3 D x y * t ^ 3)

/-- Intermediate Weierstrass coefficients `a₂` (deg 2), `a₄` (deg 4), `a₆` (deg 6) in `(x, y)`. -/
def a2Poly (x y : K) : K :=
  (P1 D x y ^ 2 - 4 * P0 D x y * P2 D x y - 4 * R1 D x y) / 4

def a4Poly (x y : K) : K :=
  (2 * P0 D x y ^ 2 * R3 D x y - P0 D x y * P1 D x y * R2 D x y +
   2 * P0 D x y * P2 D x y * R1 D x y - P1 D x y * P2 D x y * R0 D x y +
   2 * R0 D x y * R2 D x y) / 2

def a6Poly (x y : K) : K :=
  (P0 D x y ^ 2 * R2 D x y ^ 2 - 4 * P0 D x y ^ 2 * R1 D x y * R3 D x y +
   4 * P0 D x y * P1 D x y * R0 D x y * R3 D x y - 2 * P0 D x y * P2 D x y * R0 D x y * R2 D x y +
   P2 D x y ^ 2 * R0 D x y ^ 2 - 4 * R0 D x y ^ 2 * R3 D x y) / 4

/-- Short Weierstrass sextic coefficients `g(x, y)` (deg 4) and `h(x, y)` (deg 6) for
`w² = z³ + g(x, y) z + h(x, y)` in `P(1, 1, 2, 3)`. -/
def gPoly (x y : K) : K :=
  a4Poly D x y - a2Poly D x y ^ 2 / 3

def hPoly (x y : K) : K :=
  a6Poly D x y - a2Poly D x y * a4Poly D x y / 3 + 2 * a2Poly D x y ^ 3 / 27

/-- Auxiliary weight-2 coordinate `z₀ = (P₀ x₀ + R₀ s) / t` in `H⁰(X, -2K_X)`. -/
def z0Sec (s t x0 x y : K) : K :=
  (P0 D x y * x0 + R0 D x y * s) / t

/-- Numerator `W = t · w₀` of the weight-3 section in `H⁰(X, -3K_X)`. -/
def wNum (s t x0 x y z0 : K) : K :=
  -2 * R0 D x y * x0 + P1 D x y * (P0 D x y * x0 - R0 D x y * s) -
  P2 D x y * R0 D x y * t + P0 D x y * (2 * (z0 + R1 D x y) * s + R2 D x y * t)

/-- Explicit short Weierstrass weight-2 coordinate `z ∈ H⁰(X, -2K_X)` on `t ≠ 0`. -/
def zSec (s t x0 x y : K) : K :=
  -z0Sec D s t x0 x y + a2Poly D x y / 3

/-- Explicit short Weierstrass weight-3 coordinate `w ∈ H⁰(X, -3K_X)` on `t ≠ 0`. -/
def wSec (s t x0 x y : K) : K :=
  wNum D s t x0 x y (z0Sec D s t x0 x y) / (2 * t)

/-- Quadratic fiber coefficients `α(x, y, z₀)` and `β(x, y, z₀)` of `α s² + β s t + γ t² = 0`. -/
def alphaCoeff (x y z0 : K) : K :=
  R0 D x y ^ 2 - P0 D x y * P1 D x y * R0 D x y + P0 D x y ^ 2 * (z0 + R1 D x y)

def betaCoeff (x y z0 : K) : K :=
  -2 * R0 D x y * z0 + P0 D x y * P1 D x y * z0 -
  P0 D x y * P2 D x y * R0 D x y + P0 D x y ^ 2 * R2 D x y

/-- Explicit polynomial inverse map `(x, y, z, w) ↦ (s, t, x₀)` from `w² = z³ + g z + h` in
`P(1, 1, 2, 3)` back to `X ⊂ F(0, 1, 1)` (with `P₀` cancelled identically). -/
def invMap (x y z w : K) : K × K × K :=
  let z0 := -z + a2Poly D x y / 3
  let w0 := 2 * w
  let s := P0 D x y * w0 - betaCoeff D x y z0
  let t := 2 * alphaCoeff D x y z0
  let x0 := P0 D x y * R0 D x y * R2 D x y + 2 * P0 D x y * R1 D x y * z0 +
    2 * P0 D x y * z0 ^ 2 - P1 D x y * R0 D x y * z0 - P2 D x y * R0 D x y ^ 2 - R0 D x y * w0
  (s, t, x0)

/-- Explicit Bertini involution `ι(s, t, x₀, x, y) = (s', t', x₀', x, y)` directly in `F(0, 1, 1)`
coordinates (fixing `x, y, z` and negating `w`). -/
def bertiniMap (s t x0 x y : K) : K × K × K :=
  let z0 := z0Sec D s t x0 x y
  let α := alphaCoeff D x y z0
  let β := betaCoeff D x y z0
  let W := wNum D s t x0 x y z0
  (-α * s - β * t, α * t, α * x0 + R0 D x y * W)

end Definitions

/-- Explicit conversion between `F(0, 1, 1)` conic bundle equations and `P(1, 1, 2, 3)` short
Weierstrass equations for a del Pezzo surface of degree 1, together with the explicit Bertini
involution in `F(0, 1, 1)` coordinates (`mo-457256`).

Over any field `K` of characteristic `≠ 2, 3`, for a conic del Pezzo surface `X ⊂ F(0, 1, 1)` of
bidegree `(1, 2)` normalized with `A(s, t) = t`:
1. **Torus Homogeneity & Base Point**: `conicEq` has bidegree `(1, 2)` under the `G_m²`-action
   `(λ, μ) * ((s, t), (x₀, x, y)) = ((λ s, λ t), (μ x₀, λ⁻¹ μ x, λ⁻¹ μ y))`, and the unique base
   point of `|-K_X|` (`x = y = 0, x₀ ≠ 0`) lies on `X` iff `t = 0`.
2. **Question 1 (Explicit Weierstrass Coordinates & Sextic)**: The explicit sections `z = zSec`
   (bidegree `(-2, 2)`, weight 2) and `w = wSec` (bidegree `(-3, 3)`, weight 3) satisfy the short
   Weierstrass sextic `w² = z³ + g(x, y) z + h(x, y)` in `P(1, 1, 2, 3)` on `X ∩ {t ≠ 0}`, where
   `g` and `h` are explicit homogeneous polynomials in `(x, y)` of degrees `4` and `6`.
3. **Explicit Birational Inverse**: The polynomial map `invMap` sends every point `(x, y, z, w)`
   of `w² = z³ + g(x, y) z + h(x, y)` back to `X ⊂ F(0, 1, 1)` (`conicEq = 0`) and is a right
   inverse to `(zSec, wSec)` wherever `t_inv ≠ 0`.
4. **Question 2 (Explicit Bertini Involution in `F(0, 1, 1)`)**: On `X ∩ {t ≠ 0, α ≠ 0}`, the
   explicit map `bertiniMap` preserves `X`, fixes `(x, y, zSec)`, negates `wSec`, and satisfies
   `bertiniMap ∘ bertiniMap = (α², α²) * id` (an involution in the `G_m²`-quotient `F(0, 1, 1)`). -/
theorem main :
    ∀ (K : Type*) [Field K], (2 : K) ≠ 0 → (3 : K) ≠ 0 →
      ∀ (D : ConicDelPezzoData K),
        -- 1. Bidegree (1, 2) homogeneity and unique base point of |-K_X|
        ((∀ s t x0 x y lam mu : K, lam ≠ 0 →
            conicEq D (lam * s) (lam * t) (mu * x0) (lam⁻¹ * mu * x) (lam⁻¹ * mu * y) =
              lam * mu ^ 2 * conicEq D s t x0 x y) ∧
         (∀ s t x0 : K, x0 ≠ 0 → (conicEq D s t x0 0 0 = 0 ↔ t = 0))) ∧
        -- 2. Question 1: weighted homogeneity of zSec, wSec, deg(g)=4, deg(h)=6, and Weierstrass eq
        ((∀ s t x0 x y lam mu : K, lam ≠ 0 → t ≠ 0 →
            zSec D (lam * s) (lam * t) (mu * x0) (lam⁻¹ * mu * x) (lam⁻¹ * mu * y) =
              (lam⁻¹ * mu) ^ 2 * zSec D s t x0 x y ∧
            wSec D (lam * s) (lam * t) (mu * x0) (lam⁻¹ * mu * x) (lam⁻¹ * mu * y) =
              (lam⁻¹ * mu) ^ 3 * wSec D s t x0 x y) ∧
         (∀ x y c : K,
            gPoly D (c * x) (c * y) = c ^ 4 * gPoly D x y ∧
            hPoly D (c * x) (c * y) = c ^ 6 * hPoly D x y) ∧
         (∀ s t x0 x y : K, t ≠ 0 → conicEq D s t x0 x y = 0 →
            wSec D s t x0 x y ^ 2 =
              zSec D s t x0 x y ^ 3 + gPoly D x y * zSec D s t x0 x y + hPoly D x y)) ∧
        -- 3. Explicit birational inverse P(1, 1, 2, 3) -> F(0, 1, 1)
        (∀ x y z w : K, w ^ 2 = z ^ 3 + gPoly D x y * z + hPoly D x y →
          let p := invMap D x y z w
          conicEq D p.1 p.2.1 p.2.2 x y = 0 ∧
          (p.2.1 ≠ 0 →
            zSec D p.1 p.2.1 p.2.2 x y = z ∧
            wSec D p.1 p.2.1 p.2.2 x y = w)) ∧
        -- 4. Question 2: Explicit Bertini involution in F(0, 1, 1)
        (∀ s t x0 x y : K, t ≠ 0 → conicEq D s t x0 x y = 0 →
          let α := alphaCoeff D x y (z0Sec D s t x0 x y)
          α ≠ 0 →
          let p := bertiniMap D s t x0 x y
          let pp := bertiniMap D p.1 p.2.1 p.2.2 x y
          conicEq D p.1 p.2.1 p.2.2 x y = 0 ∧
          zSec D p.1 p.2.1 p.2.2 x y = zSec D s t x0 x y ∧
          wSec D p.1 p.2.1 p.2.2 x y = -wSec D s t x0 x y ∧
          pp = (α ^ 2 * s, α ^ 2 * t, α ^ 2 * x0)) := by
  sorry

end OMA.S_mo_457256
