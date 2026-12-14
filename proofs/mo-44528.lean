import OMAStatements.S_mo_44528
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_44528.main := by
  intro H hH _ psd
  set p : ℝ := 2 * H
  have hp : 1 < p := by dsimp [p]; linarith
  let e : ℝ := (1 / 4 : ℝ) ^ (p - 1)⁻¹
  have he : 0 < e := Real.rpow_pos_of_pos (by norm_num) _
  have he' : e < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hq : e ^ (p - 1) = 1 / 4 := by
    dsimp only [e]
    rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ (by linarith), Real.rpow_one]
  have hpow : e ^ p = e / 4 := calc
    _ = e ^ (p - 1) * e ^ (1 : ℝ) := by rw [← Real.rpow_add he]; congr 1; ring
    _ = _ := by rw [hq, Real.rpow_one]; ring
  let s := 1 - e
  have hs : 0 < s := sub_pos.mpr he'
  have hs' : s ≤ 1 := sub_le_self _ he.le
  have hsp : s ^ p ≤ s := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hs hs' hp.le
  have ha : |1 - s| = e := by simp [s, abs_of_pos he]
  have hb : |s - 1| = e := by rw [abs_sub_comm, ha]
  have h := psd 2 ![s, 1] ![1, -1] (by intro i; fin_cases i <;> simp [hs.le])
  have hp0 : p ≠ 0 := by linarith
  simp [Fin.sum_univ_two, max_eq_right hs', max_eq_left hs', ha, hb, Real.zero_rpow hp0] at h
  rw [hpow] at h
  linarith [show s = 1 - e from rfl]
