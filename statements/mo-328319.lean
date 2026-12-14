import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Convexity of a constant-flux Neumann solution

MathOverflow question 328319
https://mathoverflow.net/questions/328319/neumann-problem-on-a-convex-domain
Credit: @deepqntm
-/

namespace OMA.S_mo_328319

open MeasureTheory Set

private abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable def boundaryMeasure {n : ℕ} (Ω : Set (Euclidean n)) :
    Measure (Euclidean n) :=
  (Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict (frontier Ω)

/-- `g` is the weak gradient of `u`, tested against smooth functions supported
in the domain and in every constant direction. -/
private def HasWeakGradient {n : ℕ} (Ω : Set (Euclidean n))
    (u : Euclidean n → ℝ) (g : Euclidean n → Euclidean n) : Prop :=
  ∀ (φ : Euclidean n → ℝ) (v : Euclidean n), ContDiff ℝ ⊤ φ → tsupport φ ⊆ Ω →
    (∫ x in Ω, u x * fderiv ℝ φ x v) = -(∫ x in Ω, inner ℝ (g x) v * φ x)

/-- The Neumann data are imposed by Green's identity because the source allows
convex domains with nonsmooth boundary. The normalization of boundary measure
cancels in the product of the constant flux and the boundary integral. -/
private def IsNeumannSolution {n : ℕ} (Ω : Set (Euclidean n)) (u : Euclidean n → ℝ) : Prop :=
  let μ := volume.restrict Ω
  let σ := boundaryMeasure Ω
  MemLp u 2 μ ∧ ∃ g : Euclidean n → Euclidean n,
    MemLp g 2 μ ∧ HasWeakGradient Ω u g ∧
      ∀ φ : Euclidean n → ℝ, ContDiff ℝ ⊤ φ →
        (∫ x, fderiv ℝ φ x (g x) ∂μ) =
          (volume Ω).toReal / (σ univ).toReal * (∫ x, φ x ∂σ) - (∫ x, φ x ∂μ)

/-- Does a solution of `Δu = 1` with constant outward normal derivative equal
to the volume-to-perimeter ratio have a convex representative? -/
theorem main :
    ∀ (n : ℕ), 0 < n → ∀ Ω : Set (Euclidean n),
      Ω.Nonempty → IsOpen Ω → Bornology.IsBounded Ω → Convex ℝ Ω →
      0 < volume Ω → volume Ω < ⊤ →
      0 < boundaryMeasure Ω univ → boundaryMeasure Ω univ < ⊤ →
      ∀ u : Euclidean n → ℝ, IsNeumannSolution Ω u →
        ∃ v : Euclidean n → ℝ, ConvexOn ℝ Ω v ∧ u =ᵐ[volume.restrict Ω] v := by
  sorry

end OMA.S_mo_328319
