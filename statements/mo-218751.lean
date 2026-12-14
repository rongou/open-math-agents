import Mathlib

/-!
# Nearest-point sampling in a planar Poisson process

MathOverflow 218751 asks for consequences of the Gaussian location of the closest
point to a prescribed query in a homogeneous planar Poisson process.

We give two. Query independent Poisson clouds of intensities a and b in
succession, taking the second query from the first answer. The endpoint
has the same density as one query at intensity ab/(a+b). In particular,
two queries at equal intensities give the law of one query at half the
intensity. Also, evaluating a real harmonic function at the closest point
is unbiased whenever the evaluation is integrable.

The link with the point process is included. Starting with its add-one Mecke
identity and open-disk void probabilities, we compute the expected count of
closest points in every Borel set. For the simple homogeneous Poisson process
the closest point is almost surely unique. The resulting planar density is
a exp(-πa |z-c|²), with coordinate variance 1/(2πa).

Question by zhoraster, https://mathoverflow.net/questions/218751
G. Last and M. Penrose, Lectures on the Poisson Process, Theorem 4.1.
-/
noncomputable section
open Set MeasureTheory Metric Classical InnerProductSpace
open scoped ENNReal Real
namespace OMA.S_mo_218751

/-- The planar density at location z for a query from c, at intensity a. -/
def density (a : ℝ) (c z : ℂ) : ℝ :=
  a * Real.exp (-(Real.pi * a) * ‖z - c‖^2)

/-- The add-one Mecke identity for a planar point process represented by its counting measure. -/
def AddOneMecke {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (points : Ω → Measure ℂ) (a : ℝ) : Prop :=
  ∀ G : ℂ × Measure ℂ → ℝ≥0∞, Measurable G →
    (∫⁻ ω, ∫⁻ z, G (z, points ω) ∂points ω ∂P) =
      ENNReal.ofReal a * ∫⁻ z, ∫⁻ ω, G (z, points ω + Measure.dirac z) ∂P

/-- Open-disk void probabilities of the homogeneous planar Poisson process. -/
def DiskVoids {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (points : Ω → Measure ℂ) (a : ℝ) : Prop :=
  ∀ (c : ℂ) (r : ℝ), 0 ≤ r →
    P {ω | points ω (ball c r) = 0} =
      ENNReal.ofReal (Real.exp (-(Real.pi*a)*r^2))

/-- Counts the points in s attaining the nearest distance to c. -/
def nearestCount (c : ℂ) (s : Set ℂ) (η : Measure ℂ) : ℝ≥0∞ :=
  ∫⁻ z, if z ∈ s ∧ η (ball c (dist z c)) = 0 then 1 else 0 ∂η

theorem main :
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (points : Ω → Measure ℂ)
      (a : ℝ), Measurable points → 0 < a →
      AddOneMecke P points a → DiskVoids P points a →
      ∀ (c : ℂ) (s : Set ℂ), MeasurableSet s →
        (∫⁻ ω, nearestCount c s (points ω) ∂P) =
          ∫⁻ z in s, ENNReal.ofReal (density a c z)) ∧
    (∀ (a : ℝ), 0 < a → ∀ c : ℂ, (∫ z, density a c z) = 1) ∧
    (∀ (a b : ℝ), 0 < a → 0 < b → ∀ c z : ℂ,
      (∫ w, density a c w * density b w z) = density (a*b/(a+b)) c z) ∧
    (∀ (a : ℝ), 0 < a → ∀ (c : ℂ) (f : ℂ → ℝ), HarmonicOnNhd f univ →
      Integrable (fun z ↦ density a c z * f z) →
      (∫ z, density a c z * f z) = f c) := by
  sorry

end OMA.S_mo_218751
