import Mathlib

/-! # Expectation bounds on supremum of family of martingales
https://mathoverflow.net/questions/481471 -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace OMA.S_mo_481471

/-- The integrands are deterministic elementary processes, constant in time. -/
def integrand (a : ℝ) (_t : ℝ≥0) {Ω : Type*} (_ω : Ω) : ℝ := a

/-- All stopping times are the deterministic time one. -/
def stop (_a : ℝ) {Ω : Type*} (_ω : Ω) : ℝ≥0 := 1

/-- The elementary Itô integral of a constant process up to a deterministic time:
its single coefficient times the Brownian increment. -/
def terminal {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) : ℝ :=
  integrand a 0 ω * (B (stop a ω) ω - B 0 ω)

/-- On any given Brownian probability space, this individually bounded
continuous family of constant integrands has infinite expected absolute supremum.
The stopping and adaptation properties hold for every filtration, in particular
for the filtration relative to which the given motion is Brownian. -/
theorem main :
    ∀ {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ) (F : Filtration ℝ≥0 m), IsBrownianReal B P →
      (∀ a : ℝ, IsStoppingTime F (fun ω : Ω => (stop a ω : WithTop ℝ≥0))) ∧
      (∀ a : ℝ, Adapted F (fun t (ω : Ω) => integrand a t ω)) ∧
      (∀ a (ω : Ω), stop a ω ≤ 1) ∧
      (∀ ω : Ω, Continuous (fun a : ℝ => stop a ω)) ∧
      (∀ ω : Ω, Continuous (fun p : ℝ × ℝ≥0 => integrand p.1 p.2 ω)) ∧
      (∀ a : ℝ, ∃ C : ℝ, ∀ t (ω : Ω), |integrand a t ω| ≤ C) ∧
      (∫⁻ ω, ⨆ a : ℝ, ENNReal.ofReal |terminal B a ω| ∂P) = ⊤ := by
  sorry

end OMA.S_mo_481471
