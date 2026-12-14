import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Eliminating the noisy fast variable in a slow–fast system

Source: https://mathoverflow.net/questions/243515 (MRule, CC BY-SA).
Formalization: @Midvoy.

The driving path `w` starts at zero. With additive noise, the integrated fast
equation says exactly that `a - σ * w` starts at `a₀` and has derivative
`(g * u - a) / τ`. This pathwise formulation applies to every continuous
Brownian sample path. Only nonnegative times enter the equations; a path on
that half-line can be extended constantly to the left of zero.

The scalar equation below retains the history of the driving noise. The
separate frozen-input expectation uses the stationary Gaussian law given in
the question, with mean `m` and variance `τ * σ² / 2`. For the logistic
nonlinearity the actual slow paths converge uniformly on compact time
intervals to the deterministic reduced ODE as the time constant tends to zero.
-/

open Set MeasureTheory ProbabilityTheory Real
open scoped Interval

namespace OMA.S_mo_243515

/-- Output of the scalar relaxation equation with time constant `τ`,
initial value `x₀`, and continuous input `b`. -/
noncomputable def response (τ x₀ : ℝ) (b : ℝ → ℝ) (t : ℝ) : ℝ :=
  exp (-(t / τ)) * (x₀ + ∫ s in (0 : ℝ)..t, exp (s / τ) * b s / τ)

/-- The eliminated fast variable, evaluated from the slow path and the
driving path up to time `t`. The integral is an ordinary time integral. -/
noncomputable def fast (τ g σ a₀ : ℝ) (w u : ℝ → ℝ) (t : ℝ) : ℝ :=
  σ * w t + response τ a₀ (fun s ↦ g * u s - σ * w s) t

/-- The original coupled system with additive driving noise `σ dw`. -/
def Coupled (τ g σ u₀ a₀ : ℝ) (f w u a : ℝ → ℝ) : Prop :=
  u 0 = u₀ ∧ a 0 = a₀ ∧ ∀ t : ℝ, 0 < t →
    HasDerivAt u (-u t + f (a t)) t ∧
    HasDerivAt (fun s ↦ a s - σ * w s) ((g * u t - a t) / τ) t

/-- A single equation for the slow path with the fast coordinate eliminated. -/
def Reduced (τ g σ u₀ a₀ : ℝ) (f w u : ℝ → ℝ) : Prop :=
  u 0 = u₀ ∧ ∀ t : ℝ, 0 < t →
    HasDerivAt u (-u t + f (fast τ g σ a₀ w u t)) t

/-- Expected slow input after freezing the slow variable at mean `m = g*u`. -/
noncomputable def frozenLogistic (τ σ m : ℝ) : ℝ :=
  ∫ z : ℝ, sigmoid (m + (σ * sqrt (τ / 2)) * z) ∂gaussianReal 0 1

/-- For fixed noise amplitude, the slow coordinate approaches the solution of
`v' = -v + sigmoid (g*v)` uniformly on each finite time interval as `τ ↓ 0`.
The threshold is allowed to depend on the continuous driving path. -/
def AdiabaticLimit : Prop :=
  ∀ (g σ u₀ a₀ : ℝ) (w v : ℝ → ℝ), Continuous w → w 0 = 0 →
    Continuous v → u₀ ∈ Icc (0 : ℝ) 1 → v 0 = u₀ →
    (∀ t : ℝ, 0 < t → HasDerivAt v (-v t + sigmoid (g * v t)) t) →
    ∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε →
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ∈ Ioo 0 τ₀, ∀ u a : ℝ → ℝ,
      Continuous u → Continuous a → Coupled τ g σ u₀ a₀ sigmoid w u a →
      ∀ t ∈ Icc 0 T, |u t - v t| < ε

theorem main :
    (∀ (τ g σ u₀ a₀ : ℝ) (f w u a : ℝ → ℝ), 0 < τ →
      Continuous w → w 0 = 0 → Continuous u → Continuous a →
      (Coupled τ g σ u₀ a₀ f w u a ↔
        Reduced τ g σ u₀ a₀ f w u ∧ ∀ t : ℝ, 0 ≤ t → a t = fast τ g σ a₀ w u t)) ∧
    (∀ (τ g σ u₀ a₀ : ℝ) (f w u : ℝ → ℝ), 0 < τ →
      Continuous w → w 0 = 0 → Continuous u →
      (Reduced τ g σ u₀ a₀ f w u ↔ ∃ a : ℝ → ℝ, Continuous a ∧ Coupled τ g σ u₀ a₀ f w u a)) ∧
    (∀ (τ g σ u₀ a₀ : ℝ) (w u : ℝ → ℝ), 0 < τ → Continuous w → Continuous u →
      u₀ ∈ Icc (0 : ℝ) 1 → Reduced τ g σ u₀ a₀ sigmoid w u →
      ∀ t : ℝ, 0 ≤ t → u t ∈ Icc (0 : ℝ) 1) ∧
    (∀ τ σ m : ℝ, 0 < τ →
      frozenLogistic τ σ m ∈ Icc (0 : ℝ) 1 ∧
      |frozenLogistic τ σ m - sigmoid m| ≤ |σ| * sqrt (τ / 2) / 4) ∧
    AdiabaticLimit := by
  sorry

end OMA.S_mo_243515
