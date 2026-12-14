import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R3

open Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R3.H2 := by
  refine ⟨3, by norm_num, ?_⟩
  intro j n hlo hhi
  have hn1 : 1 ≤ n := (Nat.one_le_two_pow).trans hlo
  have hn : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hl : (2 : ℝ) ^ j ≤ n := by exact_mod_cast hlo
  have hu : (n : ℝ) + 1 ≤ 2 ^ (j + 1) := by exact_mod_cast Nat.succ_le_of_lt hhi
  push_cast
  let a := log (n : ℝ)
  let b := log ((n : ℝ) + 1)
  have ha : 0 ≤ a := log_nonneg (by exact_mod_cast hn1)
  have hab : a ≤ b := log_le_log hn (by linarith)
  have hb : b ≤ (j : ℝ) + 1 := by
    calc
      b ≤ log ((2 : ℝ) ^ (j + 1)) := log_le_log (by positivity) hu
      _ = ((j : ℝ) + 1) * log 2 := by simp [log_pow]
      _ ≤ _ := by
        have h := log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
        nlinarith [mul_nonneg (by positivity : 0 ≤ (j : ℝ) + 1) (by linarith : 0 ≤ 1 - log 2)]
  have hd : b - a ≤ 1 / (n : ℝ) := by
    dsimp [a, b]
    rw [← log_div (by positivity) hn.ne']
    calc
      _ ≤ ((n : ℝ) + 1) / n - 1 := log_le_sub_one_of_pos (by positivity)
      _ = _ := by field_simp <;> ring
  have hs : b ^ 2 + b * a + a ^ 2 ≤ 3 * ((j : ℝ) + 1) ^ 2 := by
    have hbb := mul_self_le_mul_self (ha.trans hab) hb
    have hba := mul_le_mul_of_nonneg_left hab (ha.trans hab)
    have haa := mul_self_le_mul_self ha hab
    nlinarith
  change b ^ 3 - a ^ 3 ≤ _
  calc
    _ = (b - a) * (b ^ 2 + b * a + a ^ 2) := by ring
    _ ≤ (1 / (2 : ℝ) ^ j) * (3 * ((j : ℝ) + 1) ^ 2) :=
      mul_le_mul (hd.trans (one_div_le_one_div_of_le (by positivity) hl)) hs
        (by have := ha.trans hab; positivity) (by positivity)
    _ = _ := by ring
