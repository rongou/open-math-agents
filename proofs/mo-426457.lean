import OMAStatements.S_mo_426457

open OMA.S_mo_426457

theorem OMA.solution : type_of% @OMA.S_mo_426457.main := by
  refine ⟨fun x y => x ^ 2 - y ^ 2, ?_, ?_, ?_⟩
  · fun_prop
  · intro x y
    have hx : deriv (fun t : ℝ => t ^ 2 - y ^ 2) = fun t => 2 * t := by
      funext t
      simpa [id] using (((hasDerivAt_id t).pow 2).sub_const (y ^ 2)).deriv
    have hy : deriv (fun t : ℝ => x ^ 2 - t ^ 2) = fun t => 0 - 2 * t := by
      funext t
      simpa [id] using ((hasDerivAt_const t (x ^ 2)).sub ((hasDerivAt_id t).pow 2)).deriv
    have hxx : deriv (fun t : ℝ => 2 * t) x = 2 := by
      simpa [id] using ((hasDerivAt_id x).const_mul (2 : ℝ)).deriv
    have hyy : deriv (fun t : ℝ => 0 - 2 * t) y = 0 - 2 := by
      simpa [id] using
        ((hasDerivAt_const y (0 : ℝ)).sub ((hasDerivAt_id y).const_mul (2 : ℝ))).deriv
    rw [hx, hy, hxx, hyy]
    norm_num
  · refine ⟨((1 : ℝ) / 2, 0), (-(1 : ℝ) / 2, 0), ?_⟩
    norm_num
