import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Probability.ConditionalProbability

/-!
# Covering a spherical cap by random hemispheres

Source: https://mathoverflow.net/questions/267347 (Cong Ma, CC BY-SA).
Credit: @davidNbreslauer.
The radius can depend on the sampled centers because its existential quantifier occurs inside
the event. Spherical area conditioned on the hemisphere is its uniform probability measure.
The hypothesis gives the inner product of unit vectors at the source's specified angle.
-/

namespace OMA.S_mo_267347
open Set MeasureTheory Metric Real
open scoped RealInnerProductSpace
noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Sphere (n : ℕ) := Metric.sphere (0 : Space n) 1

def cap {n : ℕ} (x : Sphere n) (θ : ℝ) : Set (Sphere n) :=
  {z | Real.cos θ ≤ inner ℝ (z : Space n) (x : Space n)}

def hemisLaw {n : ℕ} (x : Sphere n) : Measure (Sphere n) :=
  ProbabilityTheory.cond (volume : Measure (Space n)).toSphere (cap x (Real.pi/2))

def covered {n m : ℕ} (y : Sphere n) : Set (Fin m → Sphere n) :=
  {a | ∃ β ∈ Ioo (0:ℝ) (Real.pi/4), cap y β ⊆ ⋃ i, cap (a i) (Real.pi/2)}

theorem main : ∀ (n m : ℕ) (x y : Sphere n) (α : ℝ),
    Real.pi / 2 < α → α < 3 * Real.pi / 4 →
    inner ℝ (x : Space n) (y : Space n) = Real.cos α →
    (Measure.pi (fun _ : Fin m => hemisLaw x)).real (covered (m := m) y) =
      1 - (α / Real.pi)^m := by
  sorry

end
end OMA.S_mo_267347
