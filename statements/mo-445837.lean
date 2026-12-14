import Mathlib.Algebra.Field.Defs

/-!
# Extending a Theorem of Washington Beyond Abelian Cubics (`mo-445837`)

Formalization of MathOverflow 445837 (*Extending a theorem of Washington*):

In *Class numbers of the simplest cubic fields*, Theorem 2, L. C. Washington associates to a
rational point `(d, e)` on the elliptic curve `E_f : y² = f(x)` of an abelian monic cubic `f`
the shifted cubic `f(x + d) = x³ + b x² + c x + e²` and the depressed quartic
`q_{d, e}(x) = x⁴ - 2 b x² - 8 e x + (b² - 4 c)` (note: the original post contains a minor
typographical shift of degrees in `q_{d, e}`, writing `-2 b x³ - 8 e x²` in place of
Washington's depressed quartic `-2 b x² - 8 e x`).

This theorem extends Washington's core algebraic mechanism to **arbitrary** monic cubics
`f(x) = x³ + a₂ x² + a₁ x + a₀` over any commutative ring or field of characteristic `≠ 2`,
**without assuming `K = k(θ)` is Galois (abelian)**:

1. **Universal Discriminant Identity (`64² = 4096`)**: For every point `(d, e)` with
   `e² = f(d)`, the shifted coefficients `b = 3 d + a₂`, `c = 3 d² + 2 a₂ d + a₁` preserve the
   cubic discriminant and satisfy `disc₄(q_{d, e}) = 4096 * disc₃(f)`. In particular, in the
   non-Galois (`S₃`) case `disc₃(f)` is a non-square and `disc₄(q_{d, e})` lies in the same
   non-trivial square class (forcing `Gal(q_{d, e}) ⊆ S₄` outside `A₄`), whereas in
   Washington's abelian (`C₃`) case both are squares.
2. **Universal Ferrari Cubic Resolvent**: The Ferrari cubic resolvent `R(t)` of `q_{d, e}`
   satisfies `R(-4 x - 2 b) = -64 * f(x + d)` identically, so the cubic resolvent field of
   `q_{d, e}` is always `K = k(θ)`, whether `K / k` is Galois or non-Galois.
3. **Explicit Splitting and Vandermonde Identity**: Over any ring containing roots `θ₁, θ₂, θ₃`
   of `f` and square roots `uᵢ` of `d - θᵢ` with `e = u₁ u₂ u₃`, the four roots
   `r₁ = u₁ + u₂ + u₃`, `r₂ = u₁ - u₂ - u₃`, `r₃ = -u₁ + u₂ - u₃`, `r₄ = -u₁ - u₂ + u₃`
   factor `q_{d, e}(x) = ∏ (x - rᵢ)` and satisfy the exact Vandermonde relation
   `∏_{i < j} (rᵢ - rⱼ) = -64 * (θ₁ - θ₂) * (θ₁ - θ₃) * (θ₂ - θ₃)`.
4. **2-Descent Homomorphism (Coset Invariance mod `2 E_f`)**: Whenever three points
   `(d₁, e₁), (d₂, e₂), (d₃, e₃)` on `E_f` are collinear on `y = l x + μ` (so
   `P₁ + P₂ + P₃ = O` in `E_f`), every root `θ` of `f` satisfies
   `(d₁ - θ) * (d₂ - θ) * (d₃ - θ) = (l * θ + μ)²`, establishing that the 2-descent map
   `(d, e) ↦ (d - θ) mod (Kˣ)²` is a homomorphism independent of any Galois hypothesis.
5. **Doubling `2 E_f(k)` Gives Trivial 2-Descent and a `k`-Rational Root**: Over any field `k`
   with `2 ≠ 0`, doubling any non-2-torsion point `Q = (x₀, y₀)` on `E_f(k)` to `2 Q = (d, e)`
   with tangent slope `m = (3 x₀² + 2 a₂ x₀ + a₁) / (2 y₀)` yields `e² = f(d)`, makes `m ∈ k`
   an exact `k`-rational root of `q_{d, e}`, and makes `d - θ` an explicit square in `k(θ)` for
   every root `θ ≠ x₀` of `f`.
-/

namespace OMA.S_mo_445837

/-- Evaluation of the monic cubic polynomial `x³ + a₂ x² + a₁ x + a₀`. -/
def monicCubic {R : Type*} [CommRing R] (a2 a1 a0 x : R) : R :=
  x ^ 3 + a2 * x ^ 2 + a1 * x + a0

/-- Washington's depressed quartic `x⁴ - 2 b x² - 8 e x + (b² - 4 c)` associated to
`f(x + d) = x³ + b x² + c x + e²`. -/
def washingtonQuartic {R : Type*} [CommRing R] (b c e x : R) : R :=
  x ^ 4 - 2 * b * x ^ 2 - 8 * e * x + (b ^ 2 - 4 * c)

/-- Discriminant of the monic cubic `x³ + a₂ x² + a₁ x + a₀`. -/
def cubicDisc {R : Type*} [CommRing R] (a2 a1 a0 : R) : R :=
  a2 ^ 2 * a1 ^ 2 - 4 * a1 ^ 3 - 4 * a2 ^ 3 * a0 - 27 * a0 ^ 2 + 18 * a2 * a1 * a0

/-- Discriminant of the depressed monic quartic `x⁴ + B x² + C x + D`. -/
def depressedQuarticDisc {R : Type*} [CommRing R] (B C D : R) : R :=
  256 * D ^ 3 - 128 * B ^ 2 * D ^ 2 + 144 * B * C ^ 2 * D - 27 * C ^ 4 +
    16 * B ^ 4 * D - 4 * B ^ 3 * C ^ 2

/-- Ferrari cubic resolvent `t³ - B t² - 4 D t + (4 B D - C²)` of `x⁴ + B x² + C x + D`. -/
def ferrariResolvent {R : Type*} [CommRing R] (B C D t : R) : R :=
  t ^ 3 - B * t ^ 2 - 4 * D * t + (4 * B * D - C ^ 2)

/-- Non-Galois extension of Washington's Theorem 2 for arbitrary monic cubics. -/
theorem main :
    (∀ {R : Type*} [CommRing R] (a2 a1 a0 d e : R),
      e ^ 2 = monicCubic a2 a1 a0 d →
      let b := 3 * d + a2
      let c := 3 * d ^ 2 + 2 * a2 * d + a1
      (∀ x : R, monicCubic a2 a1 a0 (x + d) = x ^ 3 + b * x ^ 2 + c * x + e ^ 2) ∧
      cubicDisc b c (e ^ 2) = cubicDisc a2 a1 a0 ∧
      depressedQuarticDisc (-2 * b) (-8 * e) (b ^ 2 - 4 * c) = 4096 * cubicDisc a2 a1 a0) ∧
    (∀ {R : Type*} [CommRing R] (a2 a1 a0 d e : R),
      e ^ 2 = monicCubic a2 a1 a0 d →
      let b := 3 * d + a2
      let c := 3 * d ^ 2 + 2 * a2 * d + a1
      ∀ x : R,
        ferrariResolvent (-2 * b) (-8 * e) (b ^ 2 - 4 * c) (-4 * x - 2 * b) =
          -64 * monicCubic a2 a1 a0 (x + d)) ∧
    (∀ {S : Type*} [CommRing S] (θ1 θ2 θ3 d u1 u2 u3 : S),
      u1 ^ 2 = d - θ1 → u2 ^ 2 = d - θ2 → u3 ^ 2 = d - θ3 →
      let a2 := -(θ1 + θ2 + θ3)
      let a1 := θ1 * θ2 + θ2 * θ3 + θ3 * θ1
      let a0 := -(θ1 * θ2 * θ3)
      let b := 3 * d + a2
      let c := 3 * d ^ 2 + 2 * a2 * d + a1
      let e := u1 * u2 * u3
      let r1 := u1 + u2 + u3
      let r2 := u1 - u2 - u3
      let r3 := -u1 + u2 - u3
      let r4 := -u1 - u2 + u3
      e ^ 2 = monicCubic a2 a1 a0 d ∧
      (∀ x : S, washingtonQuartic b c e x = (x - r1) * (x - r2) * (x - r3) * (x - r4)) ∧
      (r1 - r2) * (r1 - r3) * (r1 - r4) * (r2 - r3) * (r2 - r4) * (r3 - r4) =
        -64 * (θ1 - θ2) * (θ1 - θ3) * (θ2 - θ3)) ∧
    (∀ {S : Type*} [CommRing S] (a2 a1 a0 d1 d2 d3 l μ θ : S),
      a2 - l ^ 2 = -(d1 + d2 + d3) →
      a1 - 2 * l * μ = d1 * d2 + d2 * d3 + d3 * d1 →
      a0 - μ ^ 2 = -(d1 * d2 * d3) →
      monicCubic a2 a1 a0 θ = 0 →
      (d1 - θ) * (d2 - θ) * (d3 - θ) = (l * θ + μ) ^ 2) ∧
    (∀ {k : Type*} [Field k], (2 : k) ≠ 0 →
      ∀ (a2 a1 a0 x0 y0 : k),
        y0 ^ 2 = monicCubic a2 a1 a0 x0 →
        y0 ≠ 0 →
        let m := (3 * x0 ^ 2 + 2 * a2 * x0 + a1) / (2 * y0)
        let d := m ^ 2 - a2 - 2 * x0
        let e := -(m * (d - x0) + y0)
        let b := 3 * d + a2
        let c := 3 * d ^ 2 + 2 * a2 * d + a1
        e ^ 2 = monicCubic a2 a1 a0 d ∧
        washingtonQuartic b c e m = 0 ∧
        ∀ θ : k, monicCubic a2 a1 a0 θ = 0 → θ ≠ x0 →
          d - θ = ((m * (θ - x0) + y0) / (θ - x0)) ^ 2) := by
  sorry

end OMA.S_mo_445837
