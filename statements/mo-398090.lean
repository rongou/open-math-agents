import Mathlib

/-!
# A convex energy with a minimizer whose gradient oscillates at the entire boundary

Nirav asks whether the two stated growth bounds on a variational integral can
coexist with a positive-surface-measure set of irregular boundary points.
The example below uses the three-dimensional unit ball and two output components.
It works for each real p ≥ 1, including the requested subquadratic range.

The integrand is continuous, convex, and depends only on the gradient matrix.
The map vanishes on the boundary and is smooth in the interior. Its membership
in W₀¹ᵖ is expressed by simultaneous Lᵖ approximation of the map and gradient
by smooth compactly supported maps and their gradients on the ball.
At every boundary point, even changing the gradient on an interior null set
cannot give it a limit from inside the ball.

https://mathoverflow.net/questions/398090/a-counterexample-to-regular-boundary-points-for-minimizers-of-variational-integr
-/
noncomputable section
open Set Real Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal NNReal
namespace OMA.S_mo_398090

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev V := EuclideanSpace ℝ (Fin 2)

/-- Squared Euclidean length of the 2-by-3 gradient matrix, computed by columns. -/
def matrixSq (z : E →L[ℝ] V) : ℝ := ∑ i : Fin 3, ‖z (EuclideanSpace.single i 1)‖^2

/-- The extended nonnegative integral also compares competitors of infinite energy. -/
def energy (F : (E →L[ℝ] V) → ℝ) (G : E → E →L[ℝ] V) : ℝ≥0∞ :=
  ∫⁻ x in ball (0:E) 1, ENNReal.ofReal (F (G x))

/-- On the open unit ball, the map and its gradient belong to the closure
of compactly supported smooth maps and their gradients in the two Lᵖ norms. -/
def ZeroSobolev (p : ℝ) (u : E → V) (G : E → E →L[ℝ] V) : Prop :=
  let μ := volume.restrict (ball (0:E) 1)
  let q := ENNReal.ofReal p
  MemLp u q μ ∧ MemLp G q μ ∧ ∃ v : ℕ → E → V,
    (∀ n, ContDiff ℝ ∞ (v n) ∧ HasCompactSupport (v n) ∧ tsupport (v n) ⊆ ball 0 1) ∧
    Tendsto (fun n ↦ eLpNorm (v n-u) q μ) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ eLpNorm (fderiv ℝ (v n)-G) q μ) atTop (𝓝 0)

theorem main : ∀ p : ℝ, 1 ≤ p →
    ∃ (F : (E →L[ℝ] V) → ℝ) (u : E → V),
      Continuous F ∧ ConvexOn ℝ univ F ∧
      (∃ lower L : ℝ, 0 < lower ∧ 0 < L ∧ ∀ z,
        lower * (matrixSq z)^(p/2) ≤ F z ∧ F z ≤ L*(1+matrixSq z)^(p/2)) ∧
      Continuous u ∧ ContDiffOn ℝ ∞ u (ball 0 1) ∧
      (∀ x ∈ frontier (ball (0:E) 1), u x=0) ∧ ZeroSobolev p u (fderiv ℝ u) ∧
      energy F (fderiv ℝ u) < ⊤ ∧
      (∀ (v : E → V) (G : E → E →L[ℝ] V), ZeroSobolev p v G → energy F (fderiv ℝ u) ≤ energy F G) ∧
      0 < μH[2] (frontier (ball (0:E) 1)) ∧
      ∀ x ∈ frontier (ball (0:E) 1), ∀ H : E → E →L[ℝ] V,
        H =ᵐ[volume.restrict (ball 0 1)] fderiv ℝ u →
        ¬ ∃ A, Tendsto H (𝓝[ball 0 1] x) (𝓝 A) := by
  sorry

end OMA.S_mo_398090
