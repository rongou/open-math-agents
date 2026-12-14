import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Sobolev space and trace theorems on a non-compact cylinder `M × (0, ∞)`

Source: https://mathoverflow.net/questions/191383
Credit: @yhay81

For a compact boundaryless Riemannian manifold `M`, the question considers the non-compact
cylinder `X = M × (0, ∞)` with boundary `∂X = M × {0}` and asks whether:
- the trace map `T : H^1(X) → H^{1/2}(∂X)` is continuous with a continuous right inverse, and
- the Poincaré inequality still holds on `X`.

Decomposing along an orthonormal eigenbasis `{φ_k}` of `Δ_M` with `μ_k = √(1 + λ_k) > 0`,
each Fourier mode `u(t)` on `(0, ∞)` has `H^1(X)`-energy `∫_0^∞ (u'(t)^2 + μ^2 u(t)^2) dt`
and `H^{1/2}(∂X)`-energy `μ * u(0)^2`. We formalize all three answers:
1. **Continuous trace with sharp constant `1`:** For any `μ > 0` and `C^1` function
   `u : ℝ → ℝ` on `[0, ∞)` vanishing at `∞` with finite `H^1` energy,
   `μ * u(0)^2 ≤ ∫ t in Set.Ioi 0, (u'(t)^2 + μ^2 * u(t)^2)`.
2. **Exact isometric Poisson right inverse:** For `μ > 0` and boundary value `g : ℝ`,
   `e(t) = g * exp(-μ * t)` satisfies `e(0) = g` and
   `∫ t in Set.Ioi 0, (e'(t)^2 + μ^2 * e(t)^2) = μ * g^2`.
3. **Failure of the Poincaré inequality on `M × (0, ∞)`:** On the `λ_0 = 0` constant mode
   of `M`, the Dirichlet test function `u_R(t) = sin(π * t / R)` on `[0, R]` satisfies
   `u_R(0) = 0`, `u_R(R) = 0`, `∫_0^R u_R(t)^2 dt = R / 2`, and
   `∫_0^R u_R'(t)^2 dt = π^2 / (2 * R)`. Hence for every `C > 0`, there exists `R > 0`
   with `∫_0^R u_R'(t)^2 dt < C * ∫_0^R u_R(t)^2 dt`, refuting any Poincaré inequality.
-/

namespace OMA.S_mo_191383

open MeasureTheory Filter

/-- The Poisson extension mode `e(t) = g * exp(-μ * t)` on `[0, ∞)`. -/
noncomputable def poissonMode (μ g t : ℝ) : ℝ :=
  g * Real.exp (-μ * t)

/-- The Dirichlet test mode `u_R(t) = sin(π * t / R)` on `[0, R]`. -/
noncomputable def dirichletMode (R t : ℝ) : ℝ :=
  Real.sin (Real.pi * t / R)

theorem main :
    (∀ (μ : ℝ) (u u' : ℝ → ℝ),
      0 < μ →
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt u (u' t) t) →
      ContinuousOn u' (Set.Ici (0 : ℝ)) →
      Tendsto u atTop (nhds 0) →
      IntegrableOn (fun t => u' t ^ 2 + μ ^ 2 * u t ^ 2) (Set.Ioi (0 : ℝ)) →
      μ * u 0 ^ 2 ≤ ∫ t in Set.Ioi (0 : ℝ), (u' t ^ 2 + μ ^ 2 * u t ^ 2)) ∧
    (∀ (μ g : ℝ), 0 < μ →
      poissonMode μ g 0 = g ∧
      (∫ t in Set.Ioi (0 : ℝ),
        (deriv (poissonMode μ g) t ^ 2 + μ ^ 2 * poissonMode μ g t ^ 2)) = μ * g ^ 2) ∧
    (∀ R : ℝ, 0 < R →
      dirichletMode R 0 = 0 ∧
      dirichletMode R R = 0 ∧
      (∫ t in (0 : ℝ)..R, (dirichletMode R t) ^ 2) = R / 2 ∧
      (∫ t in (0 : ℝ)..R, (deriv (dirichletMode R) t) ^ 2) = Real.pi ^ 2 / (2 * R)) ∧
    (∀ C : ℝ, 0 < C →
      ∃ R : ℝ, 0 < R ∧
        (∫ t in (0 : ℝ)..R, (deriv (dirichletMode R) t) ^ 2) <
          C * (∫ t in (0 : ℝ)..R, (dirichletMode R t) ^ 2)) := by
  sorry

end OMA.S_mo_191383
