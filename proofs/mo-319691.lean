import OMAStatements.S_mo_319691

open OMA.S_mo_319691

/- For x = A/B, the fraction (AB+1)/B² is reduced and differs from x by
exactly 1/B². This replaces the earlier dyadic approximation (@AkiRA-COM-FP). -/
theorem OMA.solution : type_of% @OMA.S_mo_319691.main := by
  refine ⟨1/4, 1, 1, 6, by norm_num, by norm_num, by norm_num, ?_⟩
  intro n k hn _
  let A := k+n^2
  let B := n^3+n^2
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hb : 0 < B := by dsimp [B]; positivity
  have hc : (A*B+1).Coprime B := by simp [Nat.coprime_comm]
  have h2 : (n:ℝ)^2 ≤ n^3 := pow_le_pow_right₀ hn1 (by decide : 2 ≤ 3)
  have hl : (n:ℝ)^3 ≤ (B:ℝ)^2 := by
    simp only [B,Nat.cast_add,Nat.cast_pow]
    nlinarith [hn1]
  have hu : (B:ℝ)^2 ≤ 4*(n:ℝ)^6 := by
    simp only [B,Nat.cast_add,Nat.cast_pow]
    nlinarith [hn1]
  refine ⟨A*B+1, B^2, pow_pos hb _, hc.pow_right _, ?_, ?_, ?_⟩ <;> push_cast
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  · exact one_div_le_one_div_of_le (by positivity) hl
  · have hx : inputFraction n k = (A:ℝ)/B := by simp [inputFraction,A,B]
    rw [hx, show (A:ℝ)/B - (A*B+1)/B^2 = -(1/(B:ℝ)^2) by field_simp; ring,
      abs_neg, abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) hl

