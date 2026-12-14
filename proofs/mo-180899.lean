import OMAStatements.S_mo_180899
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180899.main) := by
  intro h
  obtain ⟨u, hu⟩ := h 0 (fun s _ => s ^ 2) 0 (by fun_prop) contDiff_const fun _ => convexOn_const _ (convex_Ioi 0)
  obtain ⟨-, ho, hc, -⟩ := hu 1 one_pos
  generalize deriv (u 0) 1 = d at hc
  let R := |u 0 1| + |d| + 2
  have := hc.2 (Set.mem_univ (-R)) (Set.mem_univ R) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [show (1 / 2 : ℝ) • -R + (1 / 2 : ℝ) • R = 0 by simp] at this
  have h1 := ho R
  have h2 := ho (-R)
  simp [abs_of_nonneg (by positivity : 0 ≤ R)] at this h1 h2
  nlinarith [mul_nonneg (by linarith [neg_abs_le d] : 0 ≤ d + |d|) (by positivity : 0 ≤ |u 0 1| + |d| + 2), abs_nonneg (u 0 1), abs_nonneg d, le_abs_self (u 0 1), mul_nonneg (abs_nonneg (u 0 1)) (abs_nonneg d), sq_nonneg (|u 0 1|)]

