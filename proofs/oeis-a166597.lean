import OMAStatements.S_oeis_a166597

open OMA.S_oeis_a166597

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a166597.main) := by
  intro h
  have hg : Gap 2 3 := ⟨by norm_num, by norm_num, by norm_num, by intro r h1 h2; omega⟩
  have key := (h.2.2 2 3 (by norm_num) hg).2
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have hL : 14 * Real.log 2 ≤ Real.log 31397 := by
    have e : Real.log ((2:ℝ) ^ 14) = (14:ℕ) * Real.log 2 := Real.log_pow 2 14
    have e2 : 14 * Real.log 2 = Real.log ((2:ℝ) ^ 14) := by rw [e]; norm_num
    rw [e2]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hcast : (((3 - 2 : ℕ)) : ℝ) = 1 := by norm_num
  rw [hcast] at key
  push_cast at key
  have ha : (0:ℝ) < Real.log 2 ^ 2 := by positivity
  have hb : (0:ℝ) < Real.log 31397 ^ 2 := by
    have : (0:ℝ) < Real.log 31397 := by linarith
    positivity
  rw [div_le_div_iff₀ ha hb] at key
  nlinarith
