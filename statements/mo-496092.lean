import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Weighted Cheeger inequality on Euclidean space

Source: https://mathoverflow.net/questions/496092
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The weighted L² Poincaré bound is (h^2/4) times the squared L²
norm bounded by the weighted gradient energy. The Hausdorff measure
is normalized to coincide with Lebesgue measure on planes of its
dimension. Cuts have positive finite smaller-side weighted mass, so
the defining ratio also makes sense for weights of infinite total mass.
The zero mean condition is expressed as zero integral.
-/

namespace OMA.S_mo_496092

open MeasureTheory
open scoped ENNReal Topology

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Near each boundary point the open set is the negative side of a smooth regular function. -/
def SmoothBoundary {n : ℕ} (U : Set (Space n)) : Prop :=
  ∀ x ∈ frontier U, ∃ (V : Set (Space n)) (φ : Space n → ℝ),
    IsOpen V ∧ x ∈ V ∧ ContDiffOn ℝ ⊤ φ V ∧ φ x = 0 ∧
    fderiv ℝ φ x ≠ 0 ∧ U ∩ V = {y ∈ V | φ y < 0}

/-- The weighted volume measure. -/
noncomputable def weightedVolume {n : ℕ} (w : Space n → ℝ) : Measure (Space n) :=
  volume.withDensity (fun x => ENNReal.ofReal (w x))

/-- Normalized Hausdorff measure in codimension one. -/
noncomputable def boundaryMeasure (n : ℕ) : Measure (Space n) :=
  volume (Metric.ball (0 : Space (n - 1)) (1 / 2)) • μH[(↑(n - 1) : ℝ)]

/-- The infimum of smooth-cut weighted boundary area divided by the smaller weighted volume. -/
noncomputable def cheeger {n : ℕ} (w : Space n → ℝ) : ℝ≥0∞ :=
  let μ := weightedVolume w
  sInf {r | ∃ U : Set (Space n), IsOpen U ∧ SmoothBoundary U ∧
    0 < min (μ U) (μ Uᶜ) ∧ min (μ U) (μ Uᶜ) < ⊤ ∧
    r = (∫⁻ x in frontier U, ENNReal.ofReal (w x) ∂boundaryMeasure n) /
      min (μ U) (μ Uᶜ)}

/-- The distributional gradient, tested in every coordinate direction. -/
def IsWeakGradient {n : ℕ} (f : Space n → ℝ) (g : Space n → Space n) : Prop :=
  ∀ (φ : Space n → ℝ), ContDiff ℝ ⊤ φ → HasCompactSupport φ →
    ∀ i : Fin n,
      (∫ x, f x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        -(∫ x, (g x i) * φ x)

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (w : Space n → ℝ),
      ContDiff ℝ ⊤ w → (∀ x, 0 < w x) →
      ∀ (h : ℝ), 0 ≤ h → ENNReal.ofReal h ≤ cheeger w →
        ∀ (f : Space n → ℝ) (g : Space n → Space n),
          MemLp f 1 (weightedVolume w) → MemLp f 2 (weightedVolume w) →
          MemLp g 2 (weightedVolume w) → IsWeakGradient f g →
          (∫ x, f x ∂weightedVolume w) = 0 →
          h ^ 2 / 4 * (∫ x, (f x) ^ 2 ∂weightedVolume w) ≤
            ∫ x, ‖g x‖ ^ 2 ∂weightedVolume w := by
  sorry

end OMA.S_mo_496092
