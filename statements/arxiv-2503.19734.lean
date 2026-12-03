import Mathlib

/-!
# Polar integration of nonnegative Borel functions

Ubong Sam Idiong and Unanaowo Nyong Bassey, *Spectral Shift Functions of
Lamé Operators*, Lemma 2, equation (16).
https://arxiv.org/abs/2503.19734

In positive dimension, sphere measure is the dimension times the Lebesgue
measure of the open unit cone over each Borel set. Integration over the
ambient space then splits into angular integration on the sphere and radial
integration with the weight r to the power dimension minus one.
-/

open MeasureTheory Metric Set
open scoped ENNReal Pointwise

namespace OMA.S_arxiv_2503_19734

abbrev Space (k : ℕ) := EuclideanSpace ℝ (Fin k)

noncomputable def surface (k : ℕ) : Measure (sphere (0 : Space k) 1) :=
  (volume : Measure (Space k)).toSphere

theorem main : ∀ (k : ℕ), 0 < k → ∀ (f : Space k → ℝ≥0∞), Measurable f →
    (∀ A : Set (sphere (0 : Space k) 1), MeasurableSet A →
      surface k A = k * volume (Ioo (0 : ℝ) 1 • (Subtype.val '' A))) ∧
    (∫⁻ x, f x) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (k - 1)) *
        (∫⁻ u, f (r • (u : Space k)) ∂surface k) := by
  sorry

end OMA.S_arxiv_2503_19734
