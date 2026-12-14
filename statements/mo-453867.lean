import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Dirichlet Green function for Δ + λ on (0, L) and threshold λ₁ = (π / L)²

Source: https://mathoverflow.net/questions/453867

The asker asks whether there exists a Dirichlet Green function `G(x, y)` for the perturbed
Laplacian `Δ + λ` (`λ > 0` small) on a bounded domain `Ω`, satisfying `(Δ + λ) G(x, y) = δ_x`
in `Ω` and `G(x, y) = 0` on `∂Ω`, and what its profile around `x` is.

This statement formalizes the exact 1D model `Ω = (0, L)` (`L > 0`):
1. For `0 < λ < (π / L)²` (below the first Dirichlet eigenvalue `λ₁ = (π / L)²`), setting
   `k = √λ`, the explicit Green function
   `G(x, y) = -sin(k min(x, y)) * sin(k (L - max(x, y))) / (k * sin(k L))`
   satisfies `G(x, 0) = G(x, L) = 0`, continuity at `y = x`, `(∂_{yy} + λ) G(x, y) = 0` for
   `y ≠ x`, and the unit derivative jump `G_y(x, x⁺) - G_y(x, x⁻) = 1` (producing the piecewise
   linear singularity `|y - x| / 2 + smooth` around `y = x`).
2. At the first Dirichlet eigenvalue `λ = (π / L)²`, no distributional Green function `g` can
   satisfy `∫_0^L g(y) (φ''(y) + λ φ(y)) dy = φ(x)` for all `C²` test functions `φ` with
   `φ(0) = φ(L) = 0` (tested against `φ₁(y) = sin(π y / L)`).

Credit: @yhay81

Not stated: higher-dimensional domains `Ω ⊂ ℝ^N` (`N ≥ 2`) and the logarithmic/Newtonian
singularity expansion in `N ≥ 2`.
-/

namespace OMA.S_mo_453867

noncomputable def green1D (L lam x y : ℝ) : ℝ :=
  -(Real.sin (Real.sqrt lam * min x y) * Real.sin (Real.sqrt lam * (L - max x y))) /
    (Real.sqrt lam * Real.sin (Real.sqrt lam * L))

theorem main :
    (∀ (L lam x : ℝ),
      0 < L → 0 < lam → lam < (Real.pi / L) ^ 2 → 0 < x → x < L →
      let k := Real.sqrt lam
      let gL : ℝ → ℝ := fun y => -(Real.sin (k * y) * Real.sin (k * (L - x))) / (k * Real.sin (k * L))
      let gR : ℝ → ℝ := fun y => -(Real.sin (k * x) * Real.sin (k * (L - y))) / (k * Real.sin (k * L))
      let gL' : ℝ → ℝ := fun y => -(Real.cos (k * y) * Real.sin (k * (L - x))) / Real.sin (k * L)
      let gR' : ℝ → ℝ := fun y => (Real.sin (k * x) * Real.cos (k * (L - y))) / Real.sin (k * L)
      green1D L lam x 0 = 0 ∧
      green1D L lam x L = 0 ∧
      (∀ y ≤ x, green1D L lam x y = gL y) ∧
      (∀ y, x ≤ y → green1D L lam x y = gR y) ∧
      gL x = gR x ∧
      (∀ y, HasDerivAt gL (gL' y) y) ∧
      (∀ y, HasDerivAt gL' (-lam * gL y) y) ∧
      (∀ y, HasDerivAt gR (gR' y) y) ∧
      (∀ y, HasDerivAt gR' (-lam * gR y) y) ∧
      gR' x - gL' x = 1) ∧
    (∀ (L x : ℝ), 0 < L → 0 < x → x < L →
      ¬ ∃ (g : ℝ → ℝ), ∀ (φ φ' φ'' : ℝ → ℝ),
        (∀ y, HasDerivAt φ (φ' y) y) →
        (∀ y, HasDerivAt φ' (φ'' y) y) →
        φ 0 = 0 → φ L = 0 →
        (∫ y in (0 : ℝ)..L, g y * (φ'' y + (Real.pi / L) ^ 2 * φ y)) = φ x) := by
  sorry

end OMA.S_mo_453867
