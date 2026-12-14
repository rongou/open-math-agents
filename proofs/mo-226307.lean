import OMAStatements.S_mo_226307

open OMA.S_mo_226307 Filter Topology

theorem beyond {n p : ℕ} (hp : n+1 < p) : primeTerm n p = 0 := by
  unfold primeTerm
  split_ifs
  · have h : (n:ℝ) + 2 ≤ p := by exact_mod_cast hp
    have hd : (0:ℝ) < p-1 := by linarith
    have hs : (n:ℝ)/(p-1) + n/(p-1)^2 < 1 := by
      field_simp [hd.ne']
      nlinarith [mul_nonneg (show (0:ℝ) ≤ p by positivity) (show (0:ℝ) ≤ p - n - 2 by linarith)]
    simp [Nat.floor_eq_zero.mpr hs]
  · rfl

theorem tailFormula (n : ℕ) : tail n = primeTerm n (n+1) / n := by
  unfold tail
  rw [tsum_eq_single (n+1)]
  · simp
  · intro p hp
    by_cases h : n < p
    · simp [h, beyond (show n+1 < p by omega)]
    · simp [h]

theorem succFormula {n : ℕ} (hn : 2 ≤ n) :
    primeTerm n (n+1) = if (n+1).Prime then Real.log (n+1 : ℕ) else 0 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0:ℝ) < n := by linarith
  have hs : (n:ℝ)/n + n/n^2 = 1 + 1/n := by field_simp
  have hf : ⌊1 + 1/(n:ℝ)⌋₊ = 1 := by
    apply (Nat.floor_eq_iff (by positivity)).2
    constructor
    · norm_num
    · have := (div_lt_one hpos).2 (show (1:ℝ) < n by linarith)
      norm_num [one_div] at this ⊢
      linarith
  rw [one_div] at hf
  simp [primeTerm, Nat.cast_add, hs, hf]

theorem OMA.solution : type_of% @OMA.S_mo_226307.main := by
  constructor
  · have ht : Tendsto (fun n : ℕ => Real.log (n+1 : ℕ) / (n:ℝ)) atTop (𝓝 0) := by
      have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
      simpa [Function.comp_def] using h
    apply squeeze_zero' _ _ ht <;>
      filter_upwards [eventually_ge_atTop 2] with n hn <;> rw [tailFormula, succFormula hn]
    · split_ifs <;> positivity
    · split_ifs
      · exact le_rfl
      · simp only [zero_div]
        positivity
  · intro n _
    rw [tsum_eq_sum (s := Finset.range (n+2)), Finset.sum_range_succ, tailFormula, add_div]
    intro p hp
    exact beyond (by simp at hp; omega)
