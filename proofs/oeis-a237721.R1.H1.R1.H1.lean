import OMAReductions.R_oeis_a237721_R1_H1_R1

-- Step oeis-a237721.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a237721.R1.H1.R1
-- Credit: @absane

/-!
For `z ≥ 73.2` put `b = √z * (log z)^2 / (8π) ≥ 0`. Then `b^2 = z * (log z)^4 / (64 π^2)`,
so the squared bound `64 π^2 (ψ z - z)^2 < z (log z)^4` is `(ψ z - z)^2 < b^2`, which gives
`|ψ z - z| < b`.
-/

theorem OMA.solution : OMA.R_oeis_a237721_R1_H1_R1.H1 := by
  intro h z hz
  have hz0 : 0 ≤ z := by linarith
  have hpi : 0 < 64 * Real.pi ^ 2 := by positivity
  have hb : 0 ≤ Real.sqrt z * Real.log z ^ 2 / (8 * Real.pi) := by positivity
  apply abs_lt_of_sq_lt_sq _ hb
  have hsq : (Real.sqrt z * Real.log z ^ 2 / (8 * Real.pi)) ^ 2 =
      z * Real.log z ^ 4 / (64 * Real.pi ^ 2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hz0]
    ring
  rw [hsq, lt_div_iff₀ hpi]
  linarith [h z hz]
