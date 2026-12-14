import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Lemmas

/-!
# Effective Bounds for a Bertini-Type Result / Hurwitz Form (MO 384007)

For a projective subvariety `X subset P^n` of codimension `r` cut out set-theoretically by
`r` homogeneous polynomials of degree at most `d`, the Bertini-failure locus of `r`-planes
`V subset P^n` where `X cap V` is not smooth is controlled by the Hurwitz form `H_X`
(and the Chow form of `X_Sing`).

We formalize:
1. The explicit `r = 1, d = 2` quadric Hurwitz form `H_2` (Plucker degree `2`, total matrix
   degree `4`, independent of `n`), its `GL_2`-covariance of weight `2`, and its exact
   equivalence with non-transverse intersection in `char != 2`.
2. The explicit `r = 1, d = 3` cubic Hurwitz form `disc_3` (Plucker degree `6`, total matrix
   degree `12`, independent of `n`), its `GL_2`-covariance of weight `6`, and its vanishing
   on every binary cubic with a multiple root.
3. The general `(r, d)` effective Plucker-Riemann-Hurwitz and Bezout degree bounds
   `deg(C^v) <= delta(delta - 1) <= d^r (d^r - 1)` and total matrix-entry bound
   `2 (r + 1) d^r (d^r - 1)`, including superadditivity over irreducible components.
4. The positive-characteristic inseparable Gauss map phenomenon on the Fermat curve
   `X^(p+1) + Y^(p+1) + Z^(p+1) = 0`, whose dual has degree `p + 1 < (p + 1) p`.
-/

namespace OMA.S_mo_384007

/-- A binary quadratic form `c0 u^2 + c1 u v + c2 v^2`. -/
structure BinQuad (R : Type*) where
  c0 : R
  c1 : R
  c2 : R

/-- Discriminant of a binary quadratic form. -/
def binQuadDisc {R : Type*} [CommRing R] (q : BinQuad R) : R :=
  q.c1 ^ 2 - 4 * q.c0 * q.c2

/-- Restriction of a symmetric bilinear form (with Gram entries `b00, b01, b11` on a line basis
`(a, b)`) to the line `u a + v b`. -/
def quadricRestrict {R : Type*} [CommRing R] (b00 b01 b11 : R) : BinQuad R :=
  ⟨b00, 2 * b01, b11⟩

/-- The Hurwitz form of a quadric hypersurface evaluated on a line basis `(a, b)`. -/
def quadricHurwitz {R : Type*} [CommRing R] (b00 b01 b11 : R) : R :=
  binQuadDisc (quadricRestrict b00 b01 b11)

/-- Action of a `2 x 2` change-of-basis matrix `[[α, β], [γ, δ]]` on the Gram entries
`(b00, b01, b11)` of a symmetric bilinear form restricted to a line. -/
def gl2ActSym2 {R : Type*} [CommRing R] (α β γ δ b00 b01 b11 : R) : R × R × R :=
  (α ^ 2 * b00 + 2 * α * β * b01 + β ^ 2 * b11,
   α * γ * b00 + (α * δ + β * γ) * b01 + β * δ * b11,
   γ ^ 2 * b00 + 2 * γ * δ * b01 + δ ^ 2 * b11)

/-- A binary cubic form `c0 u^3 + c1 u^2 v + c2 u v^2 + c3 v^3`. -/
structure BinCubic (R : Type*) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R

/-- Discriminant of a binary cubic form (the Hurwitz form of a cubic hypersurface on a line). -/
def binCubicDisc {R : Type*} [CommRing R] (f : BinCubic R) : R :=
  f.c1 ^ 2 * f.c2 ^ 2 - 4 * f.c0 * f.c2 ^ 3 - 4 * f.c1 ^ 3 * f.c3
    - 27 * f.c0 ^ 2 * f.c3 ^ 2 + 18 * f.c0 * f.c1 * f.c2 * f.c3

/-- Action of a `2 x 2` change-of-basis matrix `[[α, β], [γ, δ]]` on a binary cubic form
via `(u, v) |-> (α u + β v, γ u + δ v)`. -/
def gl2ActCubic {R : Type*} [CommRing R] (α β γ δ : R) (f : BinCubic R) : BinCubic R :=
  ⟨f.c0 * α ^ 3 + f.c1 * α ^ 2 * γ + f.c2 * α * γ ^ 2 + f.c3 * γ ^ 3,
   3 * f.c0 * α ^ 2 * β + f.c1 * (2 * α * β * γ + α ^ 2 * δ)
     + f.c2 * (β * γ ^ 2 + 2 * α * γ * δ) + 3 * f.c3 * γ ^ 2 * δ,
   3 * f.c0 * α * β ^ 2 + f.c1 * (β ^ 2 * γ + 2 * α * β * δ)
     + f.c2 * (2 * β * γ * δ + α * δ ^ 2) + 3 * f.c3 * γ * δ ^ 2,
   f.c0 * β ^ 3 + f.c1 * β ^ 2 * δ + f.c2 * β * δ ^ 2 + f.c3 * δ ^ 3⟩

/-- A binary cubic form `(p u + q v)^2 (r u + s v)` having a repeated root. -/
def cubicWithDoubleRoot {R : Type*} [CommRing R] (p q r s : R) : BinCubic R :=
  ⟨p ^ 2 * r, p ^ 2 * s + 2 * p * q * r, 2 * p * q * s + q ^ 2 * r, q ^ 2 * s⟩

/-- Plucker degree upper bound `delta (delta - 1)` for the dual curve and Hurwitz form. -/
def pluckerBound (δ : ℕ) : ℕ :=
  δ * (δ - 1)

/-- Effective degree bound in the `(r + 1) x (n + 1)` subspace matrix entries, depending only
on codimension `r` and degree `d` (independent of ambient dimension `n`). -/
def bertiniMatrixDegreeBound (r d : ℕ) : ℕ :=
  2 * (r + 1) * pluckerBound (d ^ r)

/-- The Fermat form `X^(p+1) + Y^(p+1) + Z^(p+1)` of degree `p + 1`. -/
def fermatForm {R : Type*} [CommRing R] (p : ℕ) (x y z : R) : R :=
  x ^ (p + 1) + y ^ (p + 1) + z ^ (p + 1)

/-- Formal gradient `((p+1) X^p, (p+1) Y^p, (p+1) Z^p)` of the Fermat form. -/
def fermatGrad {R : Type*} [CommRing R] (p : ℕ) (x y z : R) : R × R × R :=
  (((p + 1 : ℕ) : R) * x ^ p, ((p + 1 : ℕ) : R) * y ^ p, ((p + 1 : ℕ) : R) * z ^ p)

theorem main :
    -- 1. Quadric Hurwitz form (r = 1, d = 2): GL_2-covariance of weight 2 and Bertini criterion.
    ((∀ {R : Type*} [CommRing R] (α β γ δ b00 b01 b11 : R),
        let g := gl2ActSym2 α β γ δ b00 b01 b11
        quadricHurwitz g.1 g.2.1 g.2.2 =
          (α * δ - β * γ) ^ 2 * quadricHurwitz b00 b01 b11) ∧
     (∀ {K : Type*} [Field K], (2 : K) ≠ 0 → ∀ b00 b01 b11 : K,
        quadricHurwitz b00 b01 b11 = 0 ↔
          ∃ u v : K, (u ≠ 0 ∨ v ≠ 0) ∧
            2 * (b00 * u + b01 * v) = 0 ∧ 2 * (b01 * u + b11 * v) = 0)) ∧
    -- 2. Cubic Hurwitz form (r = 1, d = 3): GL_2-covariance of weight 6 and multiple-root vanishing.
    ((∀ {K : Type*} [Field K] (α β γ δ : K) (f : BinCubic K),
        binCubicDisc (gl2ActCubic α β γ δ f) = (α * δ - β * γ) ^ 6 * binCubicDisc f) ∧
     (∀ {R : Type*} [CommRing R] (p q r s : R),
        binCubicDisc (cubicWithDoubleRoot p q r s) = 0)) ∧
    -- 3. General (r, d) effective Plucker-Riemann-Hurwitz and Bezout degree bounds.
    ((∀ δ g : ℕ, 1 ≤ δ → 2 * g ≤ (δ - 1) * (δ - 2) → 2 * δ + 2 * g - 2 ≤ pluckerBound δ) ∧
     (∀ ds : List ℕ, (ds.map pluckerBound).sum ≤ pluckerBound ds.sum) ∧
     (∀ r d δ : ℕ, δ ≤ d ^ r →
        pluckerBound δ ≤ pluckerBound (d ^ r) ∧
        2 * (r + 1) * pluckerBound δ ≤ bertiniMatrixDegreeBound r d)) ∧
    -- 4. Positive-characteristic inseparable Gauss map on the Fermat curve of degree p + 1.
    (∀ {K : Type*} [Field K] (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] (x y z : K),
      fermatGrad p x y z = (x ^ p, y ^ p, z ^ p) ∧
      (fermatForm p x y z = 0 → fermatForm p (x ^ p) (y ^ p) (z ^ p) = 0) ∧
      p + 1 < pluckerBound (p + 1)) := by
  sorry

end OMA.S_mo_384007
