import Mathlib

namespace OMA.S_arxiv_2001_09137

open Filter MeasureTheory
open scoped BigOperators Topology ENNReal

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def coordDeriv {d : ℕ} (i : Fin d) (f : Space d → ℝ) (x : Space d) :
    ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

noncomputable def laplace {d : ℕ} (f : Space d → ℝ) (x : Space d) : ℝ :=
  ∑ i, coordDeriv i (coordDeriv i f) x

noncomputable def boundaryExponent (d : ℕ) : ℝ :=
  if d = 2 then 2 * Real.sqrt 2 else (1 + Real.sqrt 17) / 2

/-- The law of the total occupation density, for super-Brownian motion
started at a unit mass at the origin. The Laplace functional uses the
nonnegative solution vanishing at infinity of the stationary log-Laplace
equation, with branching mechanism v²/2. -/
def OccupationLaw {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (localTime : Ω → Space d → ℝ) : Prop :=
  Measurable (fun q : Ω × Space d => localTime q.1 q.2) ∧
  (∀ᵐ ω ∂P, Integrable (localTime ω) ∧ ∀ᵐ x ∂volume, 0 ≤ localTime ω x) ∧
  ∀ f : Space d → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
    ∃ v : Space d → ℝ, ContDiff ℝ 2 v ∧ (∀ x, 0 ≤ v x) ∧
      Tendsto v (Bornology.cobounded (Space d)) (𝓝 0) ∧
      (∀ x, laplace v x = (v x)^2 - 2 * f x) ∧
      (∫ ω, Real.exp (-(∫ x, f x * localTime ω x)) ∂P) = Real.exp (-v 0)

noncomputable def boundaryMassApprox {d : ℕ} (localTime : Space d → ℝ) (scale : ℝ) : ℝ :=
  let α := (boundaryExponent d - 2) / (4 - (d : ℝ))
  Real.rpow scale (1 + α) * ∫ x, localTime x * Real.exp (-scale * localTime x)

noncomputable def boundaryNeighborhoodVolume {d : ℕ} (localTime : Space d → ℝ)
    (scale : ℝ) : ℝ≥0∞ :=
  let range := (volume.withDensity (fun x => ENNReal.ofReal (localTime x))).support
  volume {x | Metric.infEDist x (frontier range) ≤ ENNReal.ofReal scale⁻¹}

/-- Conjecture 3 of Hong, https://arxiv.org/abs/2001.09137, under the law
started at a unit mass at the origin. By Theorem 1.3, the total mass of the
boundary local time is the limit in probability of the total masses of
the local-time approximations. -/
theorem main : ∀ d : ℕ, (d = 2 ∨ d = 3) →
    ∃ c : ℝ, 0 < c ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (localTime : Ω → Space d → ℝ) (boundaryMass : Ω → ℝ),
      OccupationLaw P localTime → Measurable boundaryMass →
      (∀ ε : ℝ, 0 < ε → Tendsto
        (fun scale => P {ω | ε < |boundaryMassApprox (localTime ω) scale - boundaryMass ω|})
        atTop (𝓝 0)) →
      ∀ᵐ ω ∂P, Tendsto
        (fun scale : ℝ => ENNReal.ofReal (Real.rpow scale (boundaryExponent d - 2)) *
          boundaryNeighborhoodVolume (localTime ω) scale)
        atTop (𝓝 (ENNReal.ofReal (c * boundaryMass ω))) := by
  sorry

end OMA.S_arxiv_2001_09137
