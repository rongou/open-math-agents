import Mathlib.Analysis.Convex.Gauge
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Volumes of radius-one balls in Hilbert geometries

Álvarez Paiva asks for the two extrema and suggests the Euclidean and hyperbolic values.
We express both guesses for every positive dimension, with the half-log cross-ratio
convention. A properly convex Hilbert domain has a bounded open convex affine chart.

We divide every Hausdorff volume by the Euclidean unit ball volume in that dimension.
By the Busemann–Hausdorff formula the resulting density is the reciprocal of the
coordinate volume of the tangent unit ball. Any Haar coordinate volume gives the
same integral. The hyperbolic reference uses polar coordinates at curvature −1.

Source: https://mathoverflow.net/questions/157915
-/

namespace OMA.S_mo_157915

open Set MeasureTheory
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Gauge of the domain translated to the observation point. For nonzero velocity
this is the reciprocal of the parameter at which its forward ray exits the domain. -/
def forward (U : Set E) (x v : E) : ℝ := gauge {w : E | x+w ∈ U} v

def indicatrix (U : Set E) (x : E) : Set E :=
  {v | forward U x v + forward U x (-v) ≤ 2}

/-- The cross ratio is (1+backward gauge)/(1-forward gauge). Inside the domain
the denominator is positive, so this inequality cuts out exactly the open unit ball. -/
def ballOne (U : Set E) (x : E) : Set E :=
  {y | y ∈ U ∧ 1 + forward U x (-(y-x)) < Real.exp 2 * (1-forward U x (y-x))}

variable [MeasurableSpace E]

def normalizedVolume (μ : Measure E) (U : Set E) (x : E) : ℝ :=
  ∫ y in ballOne U x, (μ.real (indicatrix U y))⁻¹ ∂μ

def volumeValues (μ : Measure E) : Set ℝ :=
  {z | ∃ (U : Set E) (x : E), IsOpen U ∧ Convex ℝ U ∧ Bornology.IsBounded U ∧
    x ∈ U ∧ z = normalizedVolume μ U x}

def hyperbolicReference (n : ℕ) : ℝ :=
  (n : ℝ) * ∫ r in (0:ℝ)..1, Real.sinh r ^ (n-1)

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ],
    0 < Module.finrank ℝ E →
    IsGLB (volumeValues μ) 1 ∧ IsLUB (volumeValues μ) (hyperbolicReference (Module.finrank ℝ E)) := by
  sorry

end
end OMA.S_mo_157915
