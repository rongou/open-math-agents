import OMAStatements.S_mo_161917

open OMA.S_mo_161917

theorem OMA.solution : type_of% @OMA.S_mo_161917.main := by
  intro n₁ n₂ L C F h₁ h₂ hF _
  have hc : n₁ * n₂ ≤ 2 ^ L := by
    simpa using Fintype.card_le_of_injective F hF
  have hp : 0 < ((n₁ * n₂ : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos h₁ h₂
  have hr : ((n₁ * n₂ : ℕ) : ℝ) ≤ (2 : ℝ) ^ L := by
    exact_mod_cast hc
  have hl := Real.log_le_log hp hr
  rw [Real.log_pow] at hl
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2 hl
