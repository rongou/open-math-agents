import OMAStatements.S_mo_387119

open OMA.S_mo_387119

open Filter Topology Complex

theorem OMA.solution : type_of% @OMA.S_mo_387119.main := by
  refine ⟨fun z => Complex.exp (-(z ^ 2)), ?_, ?_, ?_⟩
  · fun_prop
  · intro t n
    have hre : ∀ x : ℝ, (-(((x : ℂ) + (t : ℂ) * I) ^ 2)).re = t ^ 2 - x ^ 2 := by
      intro x
      simp [sq, Complex.mul_re]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop 0] with x hx
      simp [Real.zero_rpow hx.ne']
    · have key : ∀ x : ℝ, ‖Complex.exp (-(((x : ℂ) + (t : ℂ) * I) ^ 2))‖ * (n : ℝ) ^ x
          = Real.exp (-(x * (x - Real.log n)) + t ^ 2) := by
        intro x
        rw [Complex.norm_exp, hre, Real.rpow_def_of_pos (by exact_mod_cast hn), ← Real.exp_add]
        congr 1
        ring
      simp_rw [key]
      apply Real.tendsto_exp_atBot.comp
      apply tendsto_atBot_add_const_right
      apply tendsto_neg_atTop_atBot.comp
      exact tendsto_id.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ _ tendsto_id)
  · intro σ
    refine ⟨((σ + 1 : ℝ) : ℂ), by simp, Complex.exp_ne_zero _⟩
