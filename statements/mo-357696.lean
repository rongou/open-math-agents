import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Divergence of the Gelfand–Leray area near an isolated plane-curve singularity

Source: https://mathoverflow.net/questions/357696
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

We consider a path of holomorphic plane curves whose central fibre
has an isolated singularity and whose positive-time fibres are regular
in a fixed ball. The area is the positive normalization
`(i/2) ω ∧ conjugate(ω)` of the source's Gelfand–Leray integral.
Divergence is local to the singularity.
-/

namespace OMA.S_mo_357696

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

noncomputable section

abbrev Plane := EuclideanSpace ℂ (Fin 2)

/-- Positive Gelfand–Leray area on the zero fibre within the given ball.
On the regular fibre its density relative to Euclidean surface area is
the inverse squared norm of the complex differential. -/
def gelFandLerayArea (R : ℝ) (f : Plane → ℂ) : ℝ≥0∞ := by
  borelize Plane
  exact ENNReal.ofReal (Real.pi / 4) *
    ∫⁻ z in {z ∈ Metric.ball (0 : Plane) R | f z = 0},
      (ENNReal.ofReal (‖fderiv ℂ f z‖ ^ 2))⁻¹ ∂μH[2]

theorem main :
    ∀ (R : ℝ), 0 < R → ∀ F : ℝ → Plane → ℂ,
      ContinuousOn (fun q : ℝ × Plane => F q.1 q.2)
        (Ico (0 : ℝ) 1 ×ˢ Metric.ball (0 : Plane) R) →
      (∀ t ∈ Ico (0 : ℝ) 1, AnalyticOnNhd ℂ (F t) (Metric.ball (0 : Plane) R)) →
      F 0 0 = 0 → fderiv ℂ (F 0) 0 = 0 →
      (∀ z ∈ Metric.ball (0 : Plane) R, F 0 z = 0 → fderiv ℂ (F 0) z = 0 → z = 0) →
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ Metric.ball (0 : Plane) R,
        F t z = 0 → fderiv ℂ (F t) z ≠ 0) →
      Tendsto (fun t => gelFandLerayArea R (F t)) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 ⊤) := by
  sorry

end

end OMA.S_mo_357696
