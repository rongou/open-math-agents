import Mathlib

/-!
# Jump size of the process in the martingale CLT argument

Source: https://mathoverflow.net/questions/320580
Credit: @marcusbuffett

Use the absolute values of the jumps in the increasing process, as in
the question. Its compensated part can vanish even when the original
martingale has jumps larger than twice the cutoff.
-/

namespace OMA.S_mo_320580

open MeasureTheory Filter
open scoped NNReal Topology ProbabilityTheory

noncomputable def largeVariation (M L : ℝ≥0 → Bool → ℝ) (ε : ℝ)
    (t : ℝ≥0) (ω : Bool) : ℝ :=
  ∑' s : ℝ≥0, if s ≤ t ∧ ε < |M s ω - L s ω| then |M s ω - L s ω| else 0

theorem main : ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool))
    (M L A : ℝ≥0 → Bool → ℝ),
    Martingale M F μ ∧
    (∀ t ω, Tendsto (fun s => M s ω) (𝓝[Set.Ici t] t) (𝓝 (M t ω))) ∧
    (∀ t ω, Tendsto (fun s => M s ω) (𝓝[Set.Iio t] t) (𝓝 (L t ω))) ∧
    IsStronglyPredictable F A ∧ (∀ ω, A 0 ω = 0 ∧ Monotone (fun t => A t ω)) ∧
    Martingale (largeVariation M L 1 - A) F μ ∧
    (∀ᵐ ω ∂μ,
      2 < |M 1 ω - (largeVariation M L 1 1 ω - A 1 ω) -
        (L 1 ω - (largeVariation M L 1 0 ω - A 0 ω))|) := by
  sorry

end OMA.S_mo_320580
