import Mathlib

/-!
# The mixed-volume limit need not exist for a continuous density

Source: https://mathoverflow.net/questions/242039

A single closed half-plane in dimension two and a finite Borel measure with
continuous nonnegative density give a counterexample for every closed ℓp
unit ball, for all real exponents p ≥ 1 and for p = ∞.
-/

namespace OMA.S_mo_242039

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- The closed half-plane to the left of the vertical axis. -/
def halfPlane : Set (ℝ × ℝ) := {z | z.1 ≤ 0}

/-- The closed ℓp unit ball in the plane, using Mathlib's ℓp norm on `WithLp`. -/
def lpBall (p : ℝ≥0∞) [Fact (1 ≤ p)] : Set (ℝ × ℝ) :=
  WithLp.toLp p ⁻¹' Metric.closedBall (0 : WithLp p (ℝ × ℝ)) 1

/-- Minkowski addition of the half-plane and a dilated set. -/
def enlarged (B : Set (ℝ × ℝ)) (r : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ a ∈ halfPlane, ∃ b ∈ B, z = a + r • b}

/-- The right-hand difference quotient used to define the mixed volume. -/
noncomputable def quotient (μ : Measure (ℝ × ℝ)) (B : Set (ℝ × ℝ)) (r : ℝ) : ℝ :=
  ((μ (enlarged B r)).toReal - (μ halfPlane).toReal) / r

theorem main : IsClosed halfPlane ∧ Convex ℝ halfPlane ∧
    ∃ f : ℝ × ℝ → ℝ, Continuous f ∧ (∀ z, 0 ≤ f z) ∧
      let μ : Measure (ℝ × ℝ) := volume.withDensity (fun z ↦ ENNReal.ofReal (f z))
      μ univ < ∞ ∧ 0 < μ halfPlane ∧
        ∀ (p : ℝ≥0∞) (hp : 1 ≤ p),
          letI : Fact (1 ≤ p) := ⟨hp⟩
          IsClosed (lpBall p) ∧ Convex ℝ (lpBall p) ∧
            ¬ ∃ L : ℝ, Tendsto (quotient μ (lpBall p)) (𝓝[>] 0) (𝓝 L) := by
  sorry

end OMA.S_mo_242039
