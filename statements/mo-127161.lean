import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace OMA.S_mo_127161

/-- Infinitesimal generator `L` of the backward semigroup for the Itô diffusion
`dX_t = μ(X_t) dt + σ(X_t) dW_t`, acting on twice-differentiable test functions `φ : ℝ → ℝ` by
`(L φ)(x) = μ(x) φ'(x) + (1/2) σ(x)^2 φ''(x)`. -/
noncomputable def itoBackwardGen (μ σ φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  μ x * deriv φ x + (1 / 2) * (σ x) ^ 2 * deriv (deriv φ) x

/-- Formal adjoint (Fokker–Planck / Kolmogorov forward) differential operator `L*` acting on
densities `f : ℝ → ℝ` by `(L* f)(x) = -(μ f)'(x) + (1/2) (σ^2 f)''(x)`. -/
noncomputable def fokkerPlanckOp (μ σ f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (fun y => μ y * f y) x + (1 / 2) * deriv (deriv (fun y => (σ y) ^ 2 * f y)) x

/-- Transition probability density of the constant-coefficient Itô diffusion
`dX_t = μ₀ dt + σ₀ dW_t` started at `0` for `t > 0`. -/
noncomputable def gaussianDiffusionDensity (μ₀ σ₀ x t : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * σ₀ ^ 2 * t))⁻¹ *
    Real.exp (-((x - μ₀ * t) ^ 2) / (2 * σ₀ ^ 2 * t))

/-- Total-variation distance between two finite measures on `ℝ`,
`‖ν₁ - ν₂‖_TV = sup_{E measurable} (|ν₁(E) - ν₂(E)| + |ν₁(Eᶜ) - ν₂(Eᶜ)|)`. -/
noncomputable def tvDist (ν₁ ν₂ : MeasureTheory.Measure ℝ) : ℝ :=
  sSup { r : ℝ | ∃ E : Set ℝ, MeasurableSet E ∧
    r = |ν₁.real E - ν₂.real E| + |ν₁.real Eᶜ - ν₂.real Eᶜ| }

/-- Derivation of the Kolmogorov forward (Fokker–Planck) equation from the semigroup framework
for a time-homogeneous Itô diffusion `dX_t = μ(X_t) dt + σ(X_t) dW_t`:
1. Integration-by-parts duality between the backward generator `L` and the Fokker–Planck operator
   `L*` on `C_c^2(ℝ)`.
2. Equivalence between the weak Kolmogorov forward Cauchy problem
   `d/dt ∫ φ(x) f(x, t) dx = ∫ (L φ)(x) f(x, t) dx` (for all `φ ∈ C_c^2(ℝ)`) and the pointwise
   Fokker–Planck PDE `∂_t f(x, t) = -(μ f)_x(x, t) + (1/2) (σ^2 f)_{xx}(x, t)`.
3. Exact verification that the Gaussian transition density solves the constant-coefficient
   Fokker–Planck equation.
4. Total-variation obstruction on `M(ℝ)`: any probability measure absolutely continuous with
   respect to Lebesgue measure has total-variation distance `2` from any Dirac mass `δ_{x₀}`,
   explaining why the forward semigroup `U_t` is not strongly continuous on `(M(ℝ), ‖·‖_TV)` and
   why its generator on densities is obtained via duality with `L`. -/
theorem main :
    (∀ (μ σ f φ : ℝ → ℝ),
      ContDiff ℝ 1 μ → ContDiff ℝ 2 σ → ContDiff ℝ 2 f →
      ContDiff ℝ 2 φ → HasCompactSupport φ →
      ∫ x, itoBackwardGen μ σ φ x * f x = ∫ x, φ x * fokkerPlanckOp μ σ f x) ∧
    (∀ (μ σ : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (t : ℝ),
      ContDiff ℝ 1 μ → ContDiff ℝ 2 σ → ContDiff ℝ 2 (fun x => f x t) →
      Continuous (fun x => deriv (fun s => f x s) t) →
      (∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        HasDerivAt (fun s => ∫ x, φ x * f x s) (∫ x, φ x * deriv (fun s => f x s) t) t) →
      ((∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
          HasDerivAt (fun s => ∫ x, φ x * f x s) (∫ x, itoBackwardGen μ σ φ x * f x t) t) ↔
        ∀ x : ℝ, deriv (fun s => f x s) t = fokkerPlanckOp μ σ (fun y => f y t) x)) ∧
    (∀ (μ₀ σ₀ x t : ℝ), 0 < σ₀ → 0 < t →
      deriv (fun s => gaussianDiffusionDensity μ₀ σ₀ x s) t =
        fokkerPlanckOp (fun _ => μ₀) (fun _ => σ₀)
          (fun y => gaussianDiffusionDensity μ₀ σ₀ y t) x) ∧
    (∀ (x₀ : ℝ) (ν : MeasureTheory.Measure ℝ),
      MeasureTheory.IsProbabilityMeasure ν →
      MeasureTheory.Measure.AbsolutelyContinuous ν MeasureTheory.volume →
      tvDist ν (MeasureTheory.Measure.dirac x₀) = 2) := by
  sorry

end OMA.S_mo_127161
