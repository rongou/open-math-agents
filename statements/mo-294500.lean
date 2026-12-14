import Mathlib

/-!
# Restriction Estimate with curved surfaces

Source: https://mathoverflow.net/questions/294500
Credit: @Eloitor

We state the proposed equivalence for each surface at the same pair of Lebesgue
exponents, including infinity. As in the displayed estimate, n is the ambient
dimension. The one-dimensional arc in the question thus occurs at n = 2.
We also include n = 1 literally, with a zero-dimensional tangent space.

The discussion of arcs suggests allowing smooth boundary. For this convention
and the Schwartz test functions see F. Nicola, Slicing surfaces and the Fourier
restriction conjecture, §1 (https://doi.org/10.1017/S0013091507000995).
The principal curvatures may have different signs.
-/

namespace OMA.S_mo_294500

open MeasureTheory
open scoped ContDiff ENNReal FourierTransform

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- At a regular point of the level set of F, the tangent space is the kernel
of DF. Up to a nonzero scalar the second fundamental form is the Hessian of
F restricted to this kernel. Nonzero Gaussian curvature means this restricted
form has trivial radical. -/
def CurvedAt (F : Space n → ℝ) (x : Space n) : Prop :=
  fderiv ℝ F x ≠ 0 ∧
    ∀ v : Space n, fderiv ℝ F x v = 0 →
      (∀ w : Space n, fderiv ℝ F x w = 0 →
        fderiv ℝ (fderiv ℝ F) x v w = 0) → v = 0

/-- Locally S is a regular level set, possibly cut by a transverse inequality.
At interior points one can take G identically one. At boundary points the
derivative of G along the level set must be nonzero. -/
def CurvedHypersurface (S : Set (Space n)) : Prop :=
  S.Nonempty ∧ IsCompact S ∧ ∀ x ∈ S,
    ∃ (U : Set (Space n)) (F G : Space n → ℝ),
      IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ F U ∧ ContDiffOn ℝ ∞ G U ∧
      (∀ y ∈ U, y ∈ S ↔ F y = 0 ∧ 0 ≤ G y) ∧ CurvedAt F x ∧
      (G x = 0 → ∃ v : Space n, fderiv ℝ F x v = 0 ∧ fderiv ℝ G x v ≠ 0)

/-- Test the restriction inequality on complex Schwartz functions. Surface
measure is Hausdorff measure of dimension n − 1 restricted to S. Its constant
normalization is absorbed in the finite bound C, which may depend on p, q and S. -/
def RestrictionEstimate (p q : ℝ≥0∞) (S : Set (Space n)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
    eLpNorm (𝓕 (f : Space n → ℂ)) q ((Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict S) ≤
      ENNReal.ofReal C * eLpNorm (f : Space n → ℂ) p volume

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ p q : ℝ≥0∞, 1 ≤ p → 1 ≤ q →
      ∀ S : Set (Space n), CurvedHypersurface S →
        (RestrictionEstimate p q S ↔ RestrictionEstimate p q (Metric.sphere (0 : Space n) 1)) := by
  sorry

end OMA.S_mo_294500

