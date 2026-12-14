import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R2_H1_R2

-- Step Erdos142.erdos_142.variants.lower.R50.H2.R3.H2.R2.H1.R2.H3: hypothesis H3 of reduction Erdos142.erdos_142.variants.lower.R50.H2.R3.H2.R2.H1.R2
-- Credit: @MatEE404
-- H3 := for each B there is C >= 1 such that for every q some integer M has
-- B x^B < log M and M <= exp (C x^C), where x = 2 + log (q + 1).
-- Proof: take C = B + 2 and M = ceil (exp (B x^B + 1)); then log M >= B x^B + 1 and
-- M <= exp (B x^B + 1) + 1 <= exp (B x^B + 2) <= exp ((B + 2) x^(B + 2)) since x >= 2.

open Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R2_H1_R2.H3 := by
  intro B
  refine ⟨B + 2, by omega, ?_⟩
  intro q
  set x : ℝ := 2 + log (q + 1 : ℝ) with hx
  have hlog : 0 ≤ log (q + 1 : ℝ) := Real.log_nonneg (by have := q.cast_nonneg (α := ℝ); linarith)
  have hx2 : 2 ≤ x := by linarith
  have hxB : 1 ≤ x ^ B := one_le_pow₀ (by linarith)
  have hBnn : (0 : ℝ) ≤ B := B.cast_nonneg
  set E : ℝ := B * x ^ B + 1 with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨⌈exp E⌉₊, ?_, ?_⟩
  · have h1 : exp E ≤ (⌈exp E⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : E ≤ log (⌈exp E⌉₊ : ℝ) := by
      have := Real.log_le_log (exp_pos E) h1
      rwa [Real.log_exp] at this
    linarith
  · have h1 : (⌈exp E⌉₊ : ℝ) < exp E + 1 := Nat.ceil_lt_add_one (exp_pos E).le
    have he1 : 2 ≤ exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have heE : 1 ≤ exp E := Real.one_le_exp hE0
    have h2 : exp E + 1 ≤ exp (E + 1) := by
      have hea : exp (E + 1) = exp E * exp 1 := Real.exp_add E 1
      rw [hea]
      nlinarith
    have h3 : E + 1 ≤ ((B + 2 : ℕ) : ℝ) * x ^ (B + 2) := by
      push_cast
      rw [pow_add]
      have hx4 : 4 ≤ x ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hx4 (by positivity : (0 : ℝ) ≤ (B + 2) * x ^ B)]
    have h4 := Real.exp_le_exp.mpr h3
    linarith
