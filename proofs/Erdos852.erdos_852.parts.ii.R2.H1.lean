-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_Erdos852_erdos_852_parts_ii_R2
/-! Round up the real cutoff and compare binary and natural logarithms. -/

theorem OMA.solution : OMA.R_Erdos852_erdos_852_parts_ii_R2.H1 := by
  intro h ε hε
  obtain ⟨j, hj⟩ := exists_nat_gt (4 / ε)
  have hjε : 4 < (j : ℝ) * ε := (div_lt_iff₀ hε).mp hj
  have hjpos : 0 < j := by
    by_contra! hz
    norm_num [Nat.eq_zero_of_le_zero hz] at hjε
  obtain ⟨X, hX⟩ := h j hjpos
  refine Filter.eventually_atTop.mpr ⟨max (X : ℝ) 4, ?_⟩
  intro x hx n hn H hH
  let N := ⌈x⌉₊
  have hxN : x ≤ (N : ℝ) := Nat.le_ceil x
  have hx4 : 4 ≤ x := (le_max_right _ _).trans hx
  have hXN : X ≤ N := by exact_mod_cast (le_max_left _ _).trans (hx.trans hxN)
  have hnN : n < N := by exact_mod_cast hn.trans_le hxN
  have hNpos : 0 < (N : ℝ) := by linarith
  have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 2 (by exact_mod_cast hNpos.ne')
  have hupper : (N : ℝ) ≤ x ^ 2 := by
    have hc : (N : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ x - 4 by linarith)]
  have hlog := (Real.log_le_log (by positivity) hpow).trans (Real.log_le_log hNpos hupper)
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hmul := mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (α := ℝ) (Nat.log 2 N))
  have hrun : (j : ℝ) * H ≤ (Nat.log 2 N : ℝ) := by exact_mod_cast hX N hXN n hnN H hH
  have hxlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  apply le_of_mul_le_mul_left (a := (j : ℝ)) _ (by exact_mod_cast hjpos)
  nlinarith [mul_le_mul_of_nonneg_right hjε.le hxlog]
