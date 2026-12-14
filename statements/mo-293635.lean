import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Finite-measure L¹–L² Cauchy-Schwarz inequality

Source: https://mathoverflow.net/questions/293635 (question body).
In analyzing an elliptic boundary value problem on a bounded domain `Ω`, the question notes
that Cauchy-Schwarz gives the `L¹`–`L²` bound `‖g‖_{L¹(Ω)} ≤ √|Ω| ‖g‖_{L²(Ω)}`.

Conventions:
* `(Ω, μ)` is an arbitrary finite measure space (`MeasureTheory.IsFiniteMeasure μ`).
* `f : Ω → ℝ` is `AEStronglyMeasurable` with `fun x => (f x) ^ 2` integrable with respect to `μ`.
* The `L¹` integral `∫ x, |f x| ∂μ` is bounded by `Real.sqrt (μ.real Set.univ) * Real.sqrt (∫ x, (f x) ^ 2 ∂μ)`.

Credit: @yhay81

Not stated here: the elliptic PDE `∫ ∇u · ∇v = ∫ F · ∇v`, the Aubin-Nitsche `L²` estimate,
the `W^{-1,p} → W^{1,p}_0` embedding, or the question's main query on `L¹` estimates for `∇u`.
-/

namespace OMA.S_mo_293635

open MeasureTheory

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ),
      AEStronglyMeasurable f μ →
      Integrable (fun x => (f x) ^ 2) μ →
      ∫ x, |f x| ∂μ ≤ Real.sqrt (μ.real Set.univ) * Real.sqrt (∫ x, (f x) ^ 2 ∂μ) := by
  sorry

end OMA.S_mo_293635
