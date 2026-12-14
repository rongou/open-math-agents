import OMAStatements.S_mo_74053
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_74053.main := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ⟨fun h => ?_, fun h => ?_⟩, fun x y z => ?_⟩
  · unfold OMA.S_mo_74053.D
    positivity
  · unfold OMA.S_mo_74053.D
    simp only [dist_comm]
  · unfold OMA.S_mo_74053.D at h
    have a0 := dist_nonneg (x := x 0) (y := y 0)
    have a1 := dist_nonneg (x := x 1) (y := y 1)
    have a2 := dist_nonneg (x := x 2) (y := y 2)
    have a3 := dist_nonneg (x := x 3) (y := y 3)
    have e0 : dist (x 0) (y 0) = 0 := by linarith
    have e1 : dist (x 1) (y 1) = 0 := by linarith
    have e2 : dist (x 2) (y 2) = 0 := by linarith
    have e3 : dist (x 3) (y 3) = 0 := by linarith
    funext i
    fin_cases i
    · exact dist_eq_zero.mp e0
    · exact dist_eq_zero.mp e1
    · exact dist_eq_zero.mp e2
    · exact dist_eq_zero.mp e3
  · subst h
    simp [OMA.S_mo_74053.D]
  · unfold OMA.S_mo_74053.D
    linarith [dist_triangle (x 0) (y 0) (z 0), dist_triangle (x 1) (y 1) (z 1), dist_triangle (x 2) (y 2) (z 2),
      dist_triangle (x 3) (y 3) (z 3)]
