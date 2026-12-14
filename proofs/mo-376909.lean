import OMAStatements.S_mo_376909

theorem OMA.solution : type_of% @OMA.S_mo_376909.main := by
  have r : ‖(1/2:ℝ)‖ < 1 := by norm_num
  have h0 : HasSum (fun n : ℕ => (1/2:ℝ)^n) 2 := hasSum_geometric_two
  have h1 : HasSum (fun n : ℕ => (n:ℝ) * (1/2:ℝ)^n) 2 := by
    have := hasSum_coe_mul_geometric_of_norm_lt_one r
    rwa [show (1/2:ℝ) / (1 - 1/2)^2 = 2 by norm_num] at this
  have h2c : HasSum (fun n : ℕ => ((n+2).choose 2 : ℝ) * (1/2:ℝ)^n) 8 := by
    have := hasSum_choose_mul_geometric_of_norm_lt_one 2 r
    rwa [show (1:ℝ) / (1 - 1/2)^(2+1) = 8 by norm_num] at this
  have h2 : HasSum (fun n : ℕ => (n:ℝ)^2 * (1/2:ℝ)^n) 6 := by
    have := ((h2c.mul_left 2).sub (h1.mul_left 3)).sub (h0.mul_left 2)
    convert this using 1
    all_goals first
      | rfl
      | (funext n; rw [Nat.cast_choose_two]; push_cast; ring)
      | norm_num
  refine ⟨fun n => (1/4:ℝ) * ((1/2:ℝ) * (1/2:ℝ)^n) + (if n = 1 then 3/4 else 0), 1, 3/2,
    fun n => ?_, ?_, ?_, ?_, by norm_num⟩
  · have : (0:ℝ) ≤ (if n = 1 then (3/4:ℝ) else 0) := by split_ifs <;> norm_num
    dsimp only
    positivity
  · have := ((h0.mul_left (1/2)).mul_left (1/4)).add (hasSum_ite_eq 1 (3/4:ℝ))
    rwa [show (1/4:ℝ) * (1/2 * 2) + 3/4 = 1 by norm_num] at this
  · have := ((h1.mul_left (1/2)).mul_left (1/4)).add (hasSum_ite_eq 1 (3/4:ℝ))
    convert this using 1
    all_goals first
      | rfl
      | (funext n; try dsimp only; split_ifs with h <;> first | (subst h; norm_num) | ring)
      | norm_num
  · have := ((h2.mul_left (1/2)).mul_left (1/4)).add (hasSum_ite_eq 1 (3/4:ℝ))
    convert this using 1
    all_goals first
      | rfl
      | (funext n; try dsimp only; split_ifs with h <;> first | (subst h; norm_num) | ring)
      | norm_num
