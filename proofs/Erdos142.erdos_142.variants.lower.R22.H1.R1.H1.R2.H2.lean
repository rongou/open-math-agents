import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R2

open Real Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R2.H2 := by
  intro A B hA hB
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((tendsto_atTop.1 (tendsto_exp_div_rpow_atTop (3 * B))) A)
  let C := max T 2
  refine ⟨exp (C ^ 2), exp_pos _, ?_⟩
  intro x hx
  dsimp only
  let t := log (log x)
  have hxpos : 0 < x := by linarith
  have hl : 1 ≤ log x := (le_log_iff_exp_le hxpos).2 (exp_one_lt_three.le.trans hx)
  have ht : 0 ≤ t := log_nonneg hl
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, ← exp_add]
  change 1 ≤ exp (C ^ 2 + -(t ^ 2)) ∨ _
  by_cases hs : t ≤ C
  · left
    apply one_le_exp_iff.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ C + t by linarith)]
  · right
    have hCt := le_of_lt (lt_of_not_ge hs)
    have ht2 : 2 ≤ t := (le_max_right T 2).trans hCt
    let m := ⌈t ^ 2⌉₊
    have hlo : t ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
    have hhi : (m : ℝ) < t ^ 2 + 1 := Nat.ceil_lt_add_one (sq_nonneg t)
    have hsq : 1 ≤ t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
    have hm : (1 : ℝ) ≤ m := hsq.trans hlo
    refine ⟨m, by exact_mod_cast hm, ?_, ?_⟩
    · apply (le_log_iff_exp_le hxpos).1
      have hcube : (m : ℝ) ≤ t ^ (3 : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
        nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht2)]
      have hp := rpow_le_rpow (Nat.cast_nonneg m) hcube hB.le
      rw [← rpow_mul ht] at hp
      have hbound := (le_div_iff₀ (rpow_pos_of_pos (by linarith : 0 < t) (3 * B))).1
        (hT t ((le_max_left T 2).trans hCt))
      exact (mul_le_mul_of_nonneg_left hp hA.le).trans
        (hbound.trans_eq (exp_log (by linarith : 0 < log x)))
    · apply exp_le_exp.mpr
      change -(m : ℝ) ≤ C ^ 2 + -(t ^ 2)
      linarith [sq_nonneg C]
