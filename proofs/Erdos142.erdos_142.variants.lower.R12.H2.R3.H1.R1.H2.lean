import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R1

-- Reused by lts-wiki: OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R1.H2 states the same proposition as OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R2.H2,
-- solved in proofs/Erdos142.erdos_142.variants.lower.R12.H2.R3.H1.R2.H2.lean (LTS c09ffbc). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos142.erdos_142.variants.lower.R12.H2.R3.H1.R2.H2.lean (via LTS Wiki)

open Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R3_H1_R1.H2 := by
  refine ⟨3, by norm_num, ?_⟩
  intro j n hlo hhi
  push_cast
  have hp : (0 : ℝ) < 2 ^ j := by positivity
  have hl : (2 : ℝ) ^ j ≤ n := by exact_mod_cast hlo
  have hn : (0 : ℝ) < n := hp.trans_le hl
  have hu : (n : ℝ) + 1 ≤ 2 ^ (j+1) := by exact_mod_cast (Nat.succ_le_of_lt hhi)
  let a := log (n : ℝ)
  let b := log ((n : ℝ) + 1)
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := pow_pos (by decide : 0 < (2:ℕ)) j; omega)
  have ha : 0 ≤ a := log_nonneg h1
  have hab : a ≤ b := log_le_log hn (by linarith)
  have hb : b ≤ (j : ℝ) + 1 := by
    calc
      _ ≤ log ((2 : ℝ) ^ (j+1)) := log_le_log (by positivity) hu
      _ = ((j : ℝ) + 1) * log 2 := by rw [log_pow]; push_cast; ring
      _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ (j : ℝ)+1 by positivity) (show 0 ≤ 1 - log 2 by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)])]
  have hd : b - a ≤ 1 / (2 : ℝ)^j := by
    calc
      _ = log (((n : ℝ)+1)/n) := (log_div (by positivity) hn.ne').symm
      _ ≤ ((n : ℝ)+1)/n - 1 := log_le_sub_one_of_pos (by positivity)
      _ = 1/n := by field_simp; ring
      _ ≤ _ := one_div_le_one_div_of_le hp hl
  change b^3 - a^3 ≤ _
  calc
    _ = (b-a)*(b*b+a*b+a*a) := by ring
    _ ≤ (1/(2:ℝ)^j)*(3*((j:ℝ)+1)^2) := by
      have hb0 : 0 ≤ b := ha.trans hab
      apply mul_le_mul hd _ (by positivity) (by positivity)
      have hA := hab.trans hb
      nlinarith [mul_self_le_mul_self (ha.trans hab) hb, mul_self_le_mul_self ha hA,
        mul_le_mul hA hb (ha.trans hab) (ha.trans hA)]
    _ = _ := by ring
