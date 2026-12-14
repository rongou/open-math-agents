import OMAStatements.S_mo_236687
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_236687.main := by
  refine ⟨fun x y => ⟨fun h => ?_, fun ⟨hx, hy⟩ => by subst hx hy; norm_num⟩, fun g z hz h => ?_,
    ⟨-1, by simp, by norm_num, by simp⟩, fun x y v w => ?_⟩
  · have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    exact ⟨by simpa using hx, by simpa using hy⟩
  · exact (mul_left_eq_self₀.mp h).resolve_right hz
  · have h1 := (((((hasDerivAt_id' (0 : ℝ)).mul_const v).const_add x).pow 2).add
      ((((hasDerivAt_id' (0 : ℝ)).mul_const w).const_add y).pow 2)).div_const 2
    exact h1.congr_deriv (by simp <;> ring)
