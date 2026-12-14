import Mathlib

open ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

namespace OMA.S_mo_363209
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

def time (t : unitInterval) : ℝ≥0 := ⟨t.val, t.property.1⟩

def endpoint (B : ℝ≥0 → Ω → ℝ) (σ : ℝ) (ω : Ω) := Real.exp (σ * B 1 ω)

def moment (B : ℝ≥0 → Ω → ℝ) (σ β : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal ((∫ t : unitInterval, Real.exp (σ * B (time t) ω)) ^ (1 / (1 - β)))

/-- An unconditional Wiener integral with the endpoint pinned by a deterministic drift. -/
def formula (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (σ β z : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal ((∫ t : unitInterval,
    Real.exp (σ * (B (time t) ω - t.val * B 1 ω) + t.val * Real.log z)) ^
      (1 / (1 - β))) ∂P

/-- The bridge formula is a version of the conditional moment, tested on every
Borel event of the observed endpoint. We use a continuous realization of Brownian motion. -/
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hc : ∀ ω, Continuous fun t => B t ω)
    (σ β : ℝ) (hs : 0 < σ) (hb : 0 < β) (hb' : β < 1),
    (∀ z : ℝ, 0 < z → formula P B σ β z < ∞) ∧
    Measurable (formula P B σ β) ∧
    ∀ s : Set ℝ, MeasurableSet s →
      (∫⁻ ω in endpoint B σ ⁻¹' s, moment B σ β ω ∂P) =
        ∫⁻ z in s, formula P B σ β z ∂P.map (endpoint B σ) := by sorry

end
end OMA.S_mo_363209
