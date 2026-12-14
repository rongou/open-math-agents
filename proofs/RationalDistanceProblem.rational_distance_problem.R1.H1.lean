import OMAReductions.R_RationalDistanceProblem_rational_distance_problem_R1
import Mathlib

/-!
Step `RationalDistanceProblem.rational_distance_problem.R1.H1`: take `P = (x, y)`. Its squared
distances to the corners `(0,0), (1,0), (1,1), (0,1)` are `a^2`, `b^2`, `c^2`, `d^2`, where
`(x-1)^2 + (y-1)^2 = b^2 + d^2 - a^2 = c^2`. A square root of the square of a rational is rational.
-/

namespace OMA.RationalDistanceStep

theorem not_irr (q : ℚ) (u v : ℝ) (h : u ^ 2 + v ^ 2 = (q : ℝ) ^ 2) :
    ¬ Irrational (Real.sqrt (u ^ 2 + v ^ 2)) := by
  rw [h, Real.sqrt_sq_eq_abs, ← Rat.cast_abs]
  exact Rat.not_irrational _

end OMA.RationalDistanceStep

open OMA.RationalDistanceStep in
theorem OMA.solution : OMA.R_RationalDistanceProblem_rational_distance_problem_R1.H1 := by
  intro x y a b c d h1 h2 h3 h4
  have hc : (x - 1) ^ 2 + (y - 1) ^ 2 = c ^ 2 := by linear_combination h2 + h3 - h1 - h4
  have e1 : ((x : ℝ) - 0) ^ 2 + ((y : ℝ) - 0) ^ 2 = (a : ℝ) ^ 2 := by
    have := congrArg (fun t : ℚ => (t : ℝ)) h1
    push_cast at this
    linear_combination this
  have e2 : ((x : ℝ) - 1) ^ 2 + ((y : ℝ) - 0) ^ 2 = (b : ℝ) ^ 2 := by
    have := congrArg (fun t : ℚ => (t : ℝ)) h2
    push_cast at this
    linear_combination this
  have e3 : ((x : ℝ) - 1) ^ 2 + ((y : ℝ) - 1) ^ 2 = (c : ℝ) ^ 2 := by
    have := congrArg (fun t : ℚ => (t : ℝ)) hc
    push_cast at this
    linear_combination this
  have e4 : ((x : ℝ) - 0) ^ 2 + ((y : ℝ) - 1) ^ 2 = (d : ℝ) ^ 2 := by
    have := congrArg (fun t : ℚ => (t : ℝ)) h3
    push_cast at this
    linear_combination this
  refine ⟨!₂[(x : ℝ), (y : ℝ)], ?_⟩
  intro i
  have hd : ∀ u v : ℝ, dist (!₂[(x : ℝ), (y : ℝ)]) (!₂[u, v]) =
      Real.sqrt (((x : ℝ) - u) ^ 2 + ((y : ℝ) - v) ^ 2) := by
    intro u v
    rw [EuclideanSpace.dist_eq]
    simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  fin_cases i
  · show ¬ Irrational (dist _ (!₂[(0 : ℝ), 0]))
    rw [hd]
    exact not_irr a _ _ e1
  · show ¬ Irrational (dist _ (!₂[(1 : ℝ), 0]))
    rw [hd]
    exact not_irr b _ _ e2
  · show ¬ Irrational (dist _ (!₂[(1 : ℝ), 1]))
    rw [hd]
    exact not_irr c _ _ e3
  · show ¬ Irrational (dist _ (!₂[(0 : ℝ), 1]))
    rw [hd]
    exact not_irr d _ _ e4
