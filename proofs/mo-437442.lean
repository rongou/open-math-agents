import OMAStatements.S_mo_437442

theorem OMA.solution : type_of% @OMA.S_mo_437442.main := by
  intro h
  apply Nat.Primes.not_summable_one_div
  refine (h.mul_left 4).of_nonneg_of_le (fun _ => by positivity) ?_
  intro p
  have hp : 2 ≤ (p : ℝ) := by
    exact_mod_cast p.property.two_le
  let r := Real.sqrt (Real.exp 1 * (p : ℝ))
  have hr : 0 < r := by dsimp [r]; positivity
  have hrsq : r ^ 2 = Real.exp 1 * (p : ℝ) := Real.sq_sqrt (by positivity)
  have hre : 1 < Real.exp (1 : ℝ) := Real.one_lt_exp_iff.mpr (by norm_num)
  have hr1 : 1 < r := by
    apply (sq_lt_sq₀ (by norm_num) hr.le).mp
    rw [hrsq]
    have hmul := mul_lt_mul_of_pos_right hre (show 0 < (p : ℝ) by linarith)
    linarith
  have hrp : r ≤ 2 * (p : ℝ) := by
    apply (sq_le_sq₀ hr.le (by linarith)).mp
    rw [hrsq]
    have hmul := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (show 0 ≤ (p : ℝ) by linarith)
    have hp' := mul_nonneg (show 0 ≤ (p : ℝ) by linarith) (show 0 ≤ 4 * (p : ℝ) - 3 by linarith)
    nlinarith only [hmul, hp']
  have hden : 0 < 1 - 1 / r := sub_pos.2 ((div_lt_one hr).mpr hr1)
  have hlog : 1 / r ≤ -Real.log (1 - 1 / r) := by
    linarith only [Real.log_le_sub_one_of_pos hden]
  have hlogp : (1 / 2 : ℝ) ≤ Real.log (p : ℝ) := by
    refine le_trans ?_ (Real.log_le_log (by norm_num) hp)
    linarith [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hrecip : 1 / (2 * (p : ℝ)) ≤ 1 / r :=
    one_div_le_one_div_of_le hr hrp
  change 1 / (p : ℝ) ≤ 4 * (-Real.log (1 - 1 / r) * Real.log (p : ℝ))
  calc
    _ = 4 * (1 / (2 * (p : ℝ)) * (1 / 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (hrecip.trans hlog) hlogp (by norm_num)
        ((by positivity : 0 ≤ 1 / (2 * (p : ℝ))).trans (hrecip.trans hlog))) (by norm_num)
