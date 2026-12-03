import Mathlib

/-!
# Differentiation along nicely shrinking sets in the unit cube

Mauro Bonafini, Ismael Medina, and Bernhard Schmitzer,
*Asymptotic analysis of domain decomposition for optimal transport*, Appendix C,
Theorem C.1.
https://arxiv.org/abs/2106.08084

Almost every point of the cube is a Lebesgue point of an integrable function.
At those points, its averages along any nicely shrinking Borel sets converge to its value.
The sets are contained in shrinking centered balls and have a uniform positive
fraction of their Lebesgue measure.
-/

namespace OMA.S_arxiv_2106_08084

open Filter MeasureTheory Metric Set
open scoped Topology

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

def cube (d : ℕ) : Set (Space d) := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}

def LebesguePointOnCube {d : ℕ} (f : Space d → ℝ) (x : Space d) : Prop :=
  Tendsto (fun r : ℝ => ⨍ y in closedBall x r,
    ‖(cube d).indicator f y - (cube d).indicator f x‖ ∂volume) (𝓝[>] 0) (𝓝 0)

theorem main : ∀ {d : ℕ} {f : Space d → ℝ}, IntegrableOn f (cube d) volume →
    ∀ᵐ x ∂(volume.restrict (cube d)),
      LebesguePointOnCube f x ∧
      ∀ (E : ℕ → Set (Space d)), (∀ n, MeasurableSet (E n) ∧ E n ⊆ cube d) →
        (∃ (a : ℝ) (r : ℕ → ℝ), 0 < a ∧ Tendsto r atTop (𝓝 0) ∧
          ∀ n, 0 < r n ∧ E n ⊆ ball x (r n) ∧
            a * volume.real (ball x (r n)) ≤ volume.real (E n)) →
        Tendsto (fun n => ⨍ y in E n, f y ∂volume) atTop (𝓝 (f x)) := by
  sorry

end OMA.S_arxiv_2106_08084
