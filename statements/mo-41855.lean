import Mathlib

/-!
# Integration with samples from a Markov chain

Source: https://mathoverflow.net/questions/41855

The base measure is volume restricted to the integration region. The
stationary distribution has density proportional to a positive weight.
For each fixed integrand, only its weighted observable needs an ergodic
law of large numbers. The ratio estimator additionally needs that law
for the chosen reference. The exceptional paths may depend on both.
No independence is required. With Z the integral of q, the factorization
uses p = q / Z and h = Z * (f / q), even for signed f.
A reference density of known integral cancels the unknown normalizer.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace OMA.S_mo_41855

variable {α : Type*} [MeasurableSpace α]

def normalizer (μ : Measure α) (q : α → ℝ) : ℝ :=
  ∫ x, q x ∂μ

def stationaryLaw (μ : Measure α) (q : α → ℝ) : Measure α :=
  μ.withDensity fun x => ENNReal.ofReal (q x / normalizer μ q)

def sampleMean (sample : ℕ → α) (g : α → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, g (sample i)) / (n : ℝ)

/-- Importance weighting, reference-density normalization, and the uniform-volume formula. -/
theorem main :
    (∀ (μ : Measure α) (q : α → ℝ),
      Measurable q → Integrable q μ → (∀ᵐ x ∂μ, 0 < q x) → 0 < normalizer μ q →
      IsProbabilityMeasure (stationaryLaw μ q) ∧
      ∀ (f : α → ℝ), Integrable f μ →
        Integrable (fun x => f x / q x) (stationaryLaw μ q) ∧
        (∫ x, f x / q x ∂ stationaryLaw μ q) = (∫ x, f x ∂μ) / normalizer μ q ∧
        (∀ᵐ x ∂μ, f x = (normalizer μ q * (f x / q x)) * (q x / normalizer μ q)) ∧
        Integrable (fun x => normalizer μ q * (f x / q x)) (stationaryLaw μ q) ∧
        (∫ x, normalizer μ q * (f x / q x) ∂ stationaryLaw μ q) = (∫ x, f x ∂μ) ∧
        ∀ (sample : ℕ → α),
          Tendsto (sampleMean sample (fun x => f x / q x)) atTop
            (𝓝 (∫ x, f x / q x ∂ stationaryLaw μ q)) →
          Tendsto (fun n => normalizer μ q * sampleMean sample (fun x => f x / q x) n)
            atTop (𝓝 (∫ x, f x ∂μ)) ∧
          ∀ (r : α → ℝ), Integrable r μ → (∫ x, r x ∂μ) = 1 →
            Tendsto (sampleMean sample (fun x => r x / q x)) atTop
              (𝓝 (∫ x, r x / q x ∂ stationaryLaw μ q)) →
            (∀ᶠ n in atTop, 0 < sampleMean sample (fun x => r x / q x) n) ∧
            Tendsto
              (fun n => sampleMean sample (fun x => f x / q x) n /
                sampleMean sample (fun x => r x / q x) n)
              atTop (𝓝 (∫ x, f x ∂μ))) ∧
    (∀ (μ : Measure α) [IsFiniteMeasure μ], 0 < μ.real univ →
      ∀ (π : Measure α) [IsProbabilityMeasure π] (v : ℝ),
        (∀ f : α → ℝ, Integrable f μ →
          (∫ x, f x ∂μ) = v * (∫ x, f x ∂π)) ↔
          v = μ.real univ ∧ π = stationaryLaw μ (fun _ => 1)) := by sorry

end OMA.S_mo_41855
