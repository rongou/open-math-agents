import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import Mathlib.Probability.Moments.Covariance
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UnitInterval

/-!
# Tightness of Berry's normalized nodal-length process

Source: Louis Gass and Giovanni Peccati, *Tightness of Stationary Nodal
Measures*, abstract and Sections 1.1–1.2, https://arxiv.org/abs/2512.17524.
The Berry model, normalization, and full-process limit question are specified in
their reference [24], Notarnicola, Peccati, and Vidotto, *Functional Convergence
of Berry's Nodal Lengths*, (1.1), (1.4), (1.7), and Question A,
https://arxiv.org/pdf/2208.07580v2.

The full nodal-length process in dimension two has almost surely continuous
paths. As in Remark 1.2 of Gass–Peccati, the space of continuous paths is
closed in the multiparameter Skorokhod space and its induced topology is
the uniform topology. Tightness can therefore be stated on continuous paths.
Proposition 1.2 of the second paper establishes the Brownian-sheet
finite-dimensional limit, leaving tightness as the open condition.
-/

namespace OMA.S_arxiv_2512_17524

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Square := unitInterval × unitInterval
abbrev NodalPath := ContinuousMap Square ℝ

local instance : MeasurableSpace NodalPath := borel NodalPath

/-- Bessel function of the first kind of order zero. -/
def besselZero (r : ℝ) : ℝ :=
  (∫ θ : ℝ in 0..(2 * Real.pi), Real.cos (r * Real.cos θ)) / (2 * Real.pi)

def berryCovariance (E : ℝ) (x y : Plane) : ℝ :=
  besselZero (2 * Real.pi * Real.sqrt E * dist x y)

def rectangle (t : Square) : Set Plane :=
  {x | x 0 ∈ Set.Icc 0 (t.1 : ℝ) ∧ x 1 ∈ Set.Icc 0 (t.2 : ℝ)}

def nodalLength (u : Plane → ℝ) (t : Square) : ℝ :=
  (μH[1] (rectangle t ∩ {x | u x = 0})).toReal

def normalizedNodalLength {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : ℝ) (B : Plane → Ω → ℝ) (t : Square) (ω : Ω) : ℝ :=
  Real.sqrt (512 * Real.pi / Real.log E) *
    (nodalLength (fun x => B x ω) t -
      ∫ η, nodalLength (fun x => B x η) t ∂P)

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ → Plane → Ω → ℝ),
      (∀ E > 1, IsGaussianProcess (B E) P ∧
        (∀ x, (∫ ω, B E x ω ∂P) = 0) ∧
        (∀ x y, covariance (B E x) (B E y) P = berryCovariance E x y) ∧
        (∀ᵐ ω ∂P, ∀ k : ℕ, ContDiff ℝ k (fun x => B E x ω))) →
      ∃ X : ℝ → Ω → NodalPath,
        (∀ E > 1, AEMeasurable (X E) P ∧
          (∀ᵐ ω ∂P, ∀ t, X E ω t = normalizedNodalLength P E (B E) t ω)) ∧
        ∀ ε : ℝ≥0∞, 0 < ε →
          ∃ K : Set NodalPath, IsCompact K ∧
            ∀ᶠ E in atTop, P {ω | X E ω ∉ K} ≤ ε := by
  sorry

end

end OMA.S_arxiv_2512_17524
