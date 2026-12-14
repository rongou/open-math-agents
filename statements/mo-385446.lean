import Mathlib

/-!
# How can we use Martingales to identify an unknown particle?

Source: https://mathoverflow.net/questions/385446
Credit: @marcusbuffett

The inverse-variance weighted classifier has a simultaneous error bound
over all guesses from m through N. Precision is the sum of the inverse
variance proxies, with a zero contribution for an uninformative
observation. Orient the centered, weighted score toward the wrong
decision under the true hypothesis. The one-step conditional
sub-Gaussian bound at one half yields an error bound exp(-precision(m)/8).
-/

open MeasureTheory Filter Finset Set

namespace OMA.S_mo_385446

noncomputable def score {Ω : Type} (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range n, Y i ω

noncomputable def precision (p : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, p i

noncomputable def likelihood {Ω : Type} (Y : ℕ → Ω → ℝ) (p : ℕ → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  Real.exp (score Y n ω / 2 - precision p n / 8)

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›) (Y : ℕ → Ω → ℝ) (p : ℕ → ℝ),
    (∀ i, 0 ≤ p i) →
    StronglyAdapted ℱ (likelihood Y p) →
    (∀ n, Integrable (likelihood Y p n) μ) →
    (∀ i, Integrable (fun ω ↦ Real.exp (Y i ω / 2 - p i / 8)) μ) →
    (∀ i, μ[(fun ω ↦ Real.exp (Y i ω / 2 - p i / 8)) | ℱ i] ≤ᵐ[μ] 1) →
    ∀ m N : ℕ,
      μ.real {ω | ∃ n ∈ Set.Icc m N, precision p n / 2 ≤ score Y n ω} ≤
        Real.exp (-(precision p m / 8)) := by
  sorry

end OMA.S_mo_385446
