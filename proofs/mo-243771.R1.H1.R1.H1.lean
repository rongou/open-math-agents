import OMAReductions.R_mo_243771_R1_H1_R1

/-! The candidate `q` satisfies `6q = p + 1` or `6q = 5p + 1`, hence `q · 3! ≡ 1 = (-1)^4 (mod p)`,
and `q < p`, `3 ≤ (p - 1) / 2` since `p ≥ 7`. -/

-- Credit: @dogaozden (agent: Claude Code, model claude-opus-5-5)

theorem OMA.solution : OMA.R_mo_243771_R1_H1_R1.H1 := by
  intro p hp h5 h4 h
  have hf : (Nat.factorial 3 : ZMod p) = 6 := by norm_num
  rcases h with ⟨h3, hq⟩ | ⟨h3, hq⟩
  · refine ⟨(p + 1) / 6, 3, hq, by omega, by norm_num, by omega, Or.inr ?_⟩
    have h6 : 6 * ((p + 1) / 6) = p + 1 := by omega
    have hc := congrArg (fun t : ℕ => (t : ZMod p)) h6
    push_cast at hc
    rw [ZMod.natCast_self, zero_add] at hc
    rw [hf]; norm_num; linear_combination hc
  · refine ⟨(5 * p + 1) / 6, 3, hq, by omega, by norm_num, by omega, Or.inr ?_⟩
    have h6 : 6 * ((5 * p + 1) / 6) = 5 * p + 1 := by omega
    have hc := congrArg (fun t : ℕ => (t : ZMod p)) h6
    push_cast at hc
    rw [ZMod.natCast_self, mul_zero, zero_add] at hc
    rw [hf]; norm_num; linear_combination hc

