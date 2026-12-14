import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1

open Filter Real Topology in
theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1.H2 := by
  show Tendsto _ _ _
  have hp (n : ℕ) : (n : ℝ) ≤ Nat.nth Nat.Prime n := by exact_mod_cast (Nat.le_add_right n 2).trans (Nat.add_two_le_nth_prime n)
  have T := tendsto_log_atTop.comp (tendsto_atTop_mono hp tendsto_natCast_atTop_atTop)
  have E := ((tendsto_const_nhds (x := (1 : ℝ))).sub (((tendsto_const_nhds (x := log 8)).div_atTop T).add (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp T))).congr' (f₂ := fun n : ℕ => (log (Nat.nth Nat.Prime n) - log 8 - log (log (Nat.nth Nat.Prime n))) / log (Nat.nth Nat.Prime n)) (Eventually.of_forall fun n => by
    have : 0 < log (Nat.nth Nat.Prime n : ℝ) := log_pos (by exact_mod_cast (Nat.prime_nth_prime n).one_lt)
    simp only [Function.comp, id]
    field_simp
    ring)
  have := tendsto_of_tendsto_of_tendsto_of_le_of_le' (f := fun n : ℕ => log (n : ℝ) / log (Nat.nth Nat.Prime n)) (by simpa using E) tendsto_const_nhds (eventually_atTop.2 ⟨2, fun n hn => ?_⟩) (eventually_atTop.2 ⟨2, fun n hn => ?_⟩)
  · simpa using this.inv₀ one_ne_zero
  all_goals
    set p := Nat.nth Nat.Prime n
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_nth_prime n).two_le
    have hl := log_pos (by linarith : (1 : ℝ) < p)
  · have c := Chebyshev.pi_ge p
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, ← Nat.primeCounting', Nat.primeCounting'_nth_eq, if_pos (Nat.prime_nth_prime n), div_le_iff₀ hl] at c
    have : log (p + 1 : ℝ) ≤ log 2 + log p := by rw [← log_mul two_ne_zero (by positivity)]; exact log_le_log (by positivity) (by linarith)
    have : log 2 ≤ log (p : ℝ) := log_le_log two_pos h2
    have := log_two_gt_d9
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : log (p : ℝ) ≤ log (8 * n * log p) := log_le_log (by positivity) (by push_cast at c; nlinarith [mul_le_mul_of_nonneg_right (show (n : ℝ) + 3 ≤ 4 * n by linarith) hl.le])
    rw [log_mul (by positivity) hl.ne', log_mul (by norm_num) (by positivity)] at this
    exact div_le_div_of_nonneg_right (by linarith) hl.le
  · rw [div_le_one hl]
    exact log_le_log (by positivity) (hp n)
