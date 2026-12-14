import Mathlib
/-! # Almost sure convergence of localized empirical suprema
https://mathoverflow.net/questions/364845 -/
namespace OMA.S_mo_364845
open MeasureTheory ProbabilityTheory Filter Set Topology
/-- Uniform norm on bounded real-valued functions. -/
noncomputable def uniformNorm {S : Type*} (g : S → ℝ) : ℝ := sSup (range fun x => |g x|)

theorem main : ∀ (Ω S : Type) [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure S) [IsProbabilityMeasure Q]
    (Z : ℕ → Ω → S), (∀ i, MeasurePreserving (Z i) P Q) → iIndepFun Z P →
    ∀ G : Set (S → ℝ), (0 : S → ℝ) ∈ G →
    (∀ g ∈ G, Measurable g ∧ BddAbove (range fun x => |g x|) ∧ Integrable g Q ∧ (∫ x, g x ∂Q) = 0) →
    ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
    ∀ᵐ ω ∂P, Tendsto (fun n => sSup ((fun g : S → ℝ => |(∑ i ∈ Finset.range n, g (Z i ω)) / Real.sqrt n|) ''
      {g ∈ G | uniformNorm g ≤ δ n})) atTop (𝓝 0) := by sorry
end OMA.S_mo_364845
