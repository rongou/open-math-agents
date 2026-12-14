import Mathlib.Init

/-!
# Manifolds with nonpositive radial curvature (`mo-420736`)

We address both parts of the question for complete Riemannian manifolds with a pole `p`:

1. **Warped-product obstruction**: For a rotationally symmetric warped product metric
   `g = dr² + f(r)² g_{S^{n-1}}` on `ℝⁿ` with a smooth pole at `r = 0` (`f(0) = 0`, `f'(0) = 1`,
   `f(r) > 0` for `r > 0`), the radial sectional curvature is `K_rad = -f'' / f` and the
   tangential sectional curvature is `K_tan = (1 - (f')²) / f²`. Nonpositive radial curvature
   forces `f'' ≥ 0`, hence `f'(r) ≥ 1`, which forces `K_tan ≤ 0` everywhere.

2. **Explicit 3-dimensional counterexample on `ℝ³`**: Consider the globally smooth, complete
   rational Riemannian metric on `ℝ³` given in Cartesian coordinates by
   `g = dx² + dy² + dz² + (2 φ(r²) + (x² + y²) φ(r²)²) (x dy - y dx)²`,
   where `r² = x² + y² + z²` and `φ(u) = (2 + u) / (1 + u)`.
   In spherical coordinates `(r, θ, φ)` with `s = sin θ` and `c = cos θ`, this metric takes the
   exact diagonal geodesic polar form `g = dr² + A(r)² dθ² + B(r, θ)² dφ²` with `A(r) = r` and
   `B(r, θ) = r s + ψ(r) s³`, `ψ(r) = r³ φ(r²)`, so `0` is a pole. Its radial cross-curvature
   vanishes identically (`R(∂_r, ∂_θ, ∂_r, ∂_φ) = 0`), every radial sectional curvature
   `K(∂_r, u ∂_θ + v ∂_φ)` is nonpositive everywhere, yet the tangential sectional curvature
   `K(∂_θ, ∂_φ)` is strictly positive along the entire equator `θ = π/2` (`s = 1, c = 0`),
   equaling `2 r² / ((r² + 1)(r⁴ + 3 r² + 1)) > 0` (in particular `1/5` at `r = 1`).
-/

namespace OMA.S_mo_420736

/-- Radial sectional curvature `K_rad = -f'' / f` of a warped product `dr² + f(r)² g_{S^{n-1}}`. -/
def warpedKRad (f f'' : Rat) : Rat := -(f'' / f)

/-- Tangential sectional curvature `K_tan = (1 - (f')²) / f²` of a warped product. -/
def warpedKTan (f f' : Rat) : Rat := (1 - f' * f') / (f * f)

/-- Smooth rational profile `φ(u) = (2 + u) / (1 + u)` on `u ≥ 0`. -/
def phiFn (u : Rat) : Rat := (2 + u) / (1 + u)

/-- Radial perturbation `ψ(r) = r³ φ(r²)`. -/
def psiFn (r : Rat) : Rat := r * r * r * phiFn (r * r)

/-- First derivative `ψ'(r) = r² (3 r⁴ + 7 r² + 6) / (r² + 1)²`. -/
def psiDeriv (r : Rat) : Rat :=
  r * r * (3 * r * r * r * r + 7 * r * r + 6) / ((r * r + 1) * (r * r + 1))

/-- Second derivative `ψ''(r) = 2 r (3 r⁶ + 9 r⁴ + 8 r² + 6) / (r² + 1)³`. -/
def psiDeriv2 (r : Rat) : Rat :=
  2 * r * (3 * r * r * r * r * r * r + 9 * r * r * r * r + 8 * r * r + 6) /
    ((r * r + 1) * (r * r + 1) * (r * r + 1))

/-- Angular metric coefficient `A(r) = r` in `dr² + A(r)² dθ² + B(r, θ)² dφ²`. -/
def metricA (r : Rat) : Rat := r

/-- Azimuthal metric coefficient `B(r, θ) = r sin θ + ψ(r) sin³ θ` (with `s = sin θ`). -/
def metricB (r s : Rat) : Rat := r * s + psiFn r * (s * s * s)

/-- Radial derivative `B_r(r, θ) = sin θ + ψ'(r) sin³ θ`. -/
def metricB_r (r s : Rat) : Rat := s + psiDeriv r * (s * s * s)

/-- Second radial derivative `B_{rr}(r, θ) = ψ''(r) sin³ θ`. -/
def metricB_rr (r s : Rat) : Rat := psiDeriv2 r * (s * s * s)

/-- Second angular derivative `B_{θθ}(r, θ) = -r sin θ + ψ(r)(6 sin θ cos² θ - 3 sin³ θ)`. -/
def metricB_tt (r s c : Rat) : Rat :=
  -(r * s) + psiFn r * (6 * s * c * c - 3 * s * s * s)

/-- Cartesian perturbation `(2 φ(r²) + ρ² φ(r²)²) ρ⁴` where `ρ = r sin θ`. -/
def cartesianPerturb (r s : Rat) : Rat :=
  (2 * phiFn (r * r) + (r * r * s * s) * (phiFn (r * r) * phiFn (r * r))) *
    ((r * r * s * s) * (r * r * s * s))

/-- Sectional curvature `K(∂_r, u ∂_θ + v ∂_φ)` of a radial 2-plane (using `A_{rr} = 0` and
`R(∂_r, ∂_θ, ∂_r, ∂_φ) = 0`). -/
def radialK (r s u v : Rat) : Rat :=
  -(v * v * metricB r s * metricB_rr r s) /
    (u * u * (metricA r * metricA r) + v * v * (metricB r s * metricB r s))

/-- Tangential sectional curvature `K(∂_θ, ∂_φ) = (-A B_{θθ} - A² A_r B_r) / (A³ B)`
(using `A_θ = 0` and `A_r = 1`). -/
def tangentialK (r s c : Rat) : Rat :=
  (-(metricA r * metricB_tt r s c) - (metricA r * metricA r) * metricB_r r s) /
    (metricA r * metricA r * metricA r * metricB r s)

/-- Main theorem:
1. Warped-product obstruction: for `f > 0`, `K_rad ≤ 0 ↔ 0 ≤ f''`, and `f' ≥ 1` forces `K_tan ≤ 0`.
2. Smooth complete 3D realization on `ℝ³`: `B(r, θ)² - (r sin θ)² = cartesianPerturb(r, sin θ) ≥ 0`,
   so `g ≥ g_Eucl` globally with a pole at the origin.
3. Global nonpositive radial curvature: for all `r > 0`, `s = sin θ > 0`, and non-degenerate
   radial planes `(u, v)`, `B(r, s) > 0`, `B_{rr}(r, s) ≥ 0`, and `radialK r s u v ≤ 0`.
4. Strictly positive tangential curvature on the equator (`s = 1, c = 0`): for all `r > 0`,
   `tangentialK r 1 0 = 2 r² / ((r² + 1)(r⁴ + 3 r² + 1)) > 0`, with concrete witness
   `tangentialK 1 1 0 = 1 / 5`. -/
theorem main :
    (∀ f f' f'' : Rat, 0 < f →
      (warpedKRad f f'' ≤ 0 ↔ 0 ≤ f'') ∧
      (1 ≤ f' → warpedKTan f f' ≤ 0)) ∧
    (∀ r s : Rat,
      metricB r s * metricB r s - (r * s) * (r * s) = cartesianPerturb r s ∧
      0 ≤ cartesianPerturb r s) ∧
    (∀ r s u v : Rat, 0 < r → 0 < s →
      0 < u * u * (metricA r * metricA r) + v * v * (metricB r s * metricB r s) →
      0 < metricB r s ∧ 0 ≤ metricB_rr r s ∧ radialK r s u v ≤ 0) ∧
    ((∀ r : Rat, 0 < r →
      tangentialK r 1 0 =
        (2 * r * r) / ((r * r + 1) * (r * r * r * r + 3 * r * r + 1)) ∧
      0 < tangentialK r 1 0) ∧
      tangentialK 1 1 0 = 1 / 5) := by
  sorry

end OMA.S_mo_420736
