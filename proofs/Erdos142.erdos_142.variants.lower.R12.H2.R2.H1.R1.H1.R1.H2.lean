import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R2_H1_R1_H1_R1

open Real

/-! Take `C = B + 1`: with `x = 1 + log r ≥ 1`, `B x^B < (B+1) x^(B+1) ≤ log N`, so
`exp (B x^B) < N` and `exp (B x^B) * N < N^2`. -/

namespace OMA.ProverW31

theorem an : ∀ B : ℕ, ∃ C : ℕ, 0 < C ∧ ∀ N r : ℕ, 0 < N → 0 < r →
    C * (1 + log (r : ℝ))^C ≤ log (N : ℝ) →
      exp (B * (1 + log (r : ℝ))^B) * N < (N : ℝ)^2 := by
  intro B
  refine ⟨B + 1, by omega, ?_⟩
  intro N r hN hr h
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hx : 1 ≤ 1 + Real.log r := by linarith [Real.log_nonneg hr1]
  set x := 1 + Real.log r with hxdef
  have hxB : 1 ≤ x ^ B := one_le_pow₀ hx
  have hlt : (B : ℝ) * x ^ B < ((B + 1 : ℕ) : ℝ) * x ^ (B + 1) := by
    push_cast
    have : x ^ B ≤ x ^ (B + 1) := pow_le_pow_right₀ hx (Nat.le_succ B)
    nlinarith
  have hlog : (B : ℝ) * x ^ B < Real.log N := lt_of_lt_of_le hlt h
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hexp : Real.exp ((B : ℝ) * x ^ B) < N := by
    calc Real.exp ((B : ℝ) * x ^ B) < Real.exp (Real.log N) := Real.exp_lt_exp.mpr hlog
      _ = N := Real.exp_log hNpos
  calc Real.exp (B * x ^ B) * N < N * N := mul_lt_mul_of_pos_right hexp hNpos
    _ = (N : ℝ) ^ 2 := by ring

end OMA.ProverW31

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R2_H1_R1_H1_R1.H2 := OMA.ProverW31.an
