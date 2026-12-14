import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Support

/-!
# Cosine transform of a finite Borel measure on the unit sphere

Source: https://mathoverflow.net/questions/160113 (Question 1 and Remarks 2–3).
Credit: @yhay81

Question 1 asks for a characterization of distributions `μ` on the unit sphere
`S^n ⊂ ℝ^{n+1}` for which the cosine transform `F(v) = ∫_{S^n} |⟪ξ, v⟫| dμ(ξ)` defines a norm
on `ℝ^{n+1}`, noting in Remark 3 that for `n = 1` a nonnegative Borel measure works precisely
when its support is not contained in a line through the origin.

We formalize the characterization for any finite Borel measure `μ` on the unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` in any dimension `n`: the cosine
transform `F` always defines a seminorm on `EuclideanSpace ℝ (Fin (n + 1))`, and it is a
norm (`∀ v, F v = 0 → v = 0`) if and only if for every nonzero `v`, there exists
`ξ ∈ μ.support` with `⟪ξ, v⟫ ≠ 0` (i.e., `μ.support` is not contained in any proper
hyperplane).

Not stated here: the general signed-measure / Schwartz-distribution case of Question 1, or
the asymmetric version in Question 2.
-/

namespace OMA.S_mo_160113

open MeasureTheory

/-- The unit sphere `S^n ⊂ ℝ^{n+1}`. -/
abbrev Sphere (n : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The cosine transform of a measure `μ` on the unit sphere in `ℝ^{n+1}`. -/
noncomputable def cosineTransform {n : ℕ} [MeasurableSpace (Sphere n)]
    (μ : Measure (Sphere n)) (v : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∫ ξ, |@inner ℝ _ _ ξ.1 v| ∂μ

/-- For any finite Borel measure `μ` on the unit sphere `S^n ⊂ ℝ^{n+1}`, its cosine transform
defines a seminorm on `ℝ^{n+1}`, and it is a norm if and only if `μ.support` is not contained
in any proper hyperplane. -/
theorem main :
    ∀ (n : ℕ) [MeasurableSpace (Sphere n)] [BorelSpace (Sphere n)]
      (μ : Measure (Sphere n)) [IsFiniteMeasure μ],
      (∀ v, 0 ≤ cosineTransform μ v) ∧
      (∀ (c : ℝ) (v : EuclideanSpace ℝ (Fin (n + 1))),
        cosineTransform μ (c • v) = |c| * cosineTransform μ v) ∧
      (∀ v w, cosineTransform μ (v + w) ≤ cosineTransform μ v + cosineTransform μ w) ∧
      ((∀ v, cosineTransform μ v = 0 → v = 0) ↔
        ∀ v : EuclideanSpace ℝ (Fin (n + 1)), v ≠ 0 →
          ∃ ξ ∈ μ.support, @inner ℝ _ _ ξ.1 v ≠ 0) := by
  sorry

end OMA.S_mo_160113
