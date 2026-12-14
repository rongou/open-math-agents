import OMAReductions.R_Erdos1101_erdos_1101_parts_ii_R1

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos1101_erdos_1101_parts_ii_R1.H1 := by
  rintro ⟨u, hu, hcop, ⟨C, hC⟩, gap, growth⟩
  have su := strictMono_nat_of_lt_succ hu
  refine ⟨u, ⟨su, hcop, summable_of_sum_range_le (fun _ => by positivity) hC, fun ε hε => ?_⟩, isLittleO_iff.2 fun ε hε => ?_⟩
  · obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
    obtain ⟨X, hX⟩ := gap (q + 1) (by omega)
    refine eventually_atTop.2 ⟨X, fun x hx k hk => (hX x hx k hk).trans_le ?_⟩
    gcongr
    · exact inv_nonneg.2 (tprod_nonneg fun i => sub_nonneg.2 (by simpa using Nat.cast_inv_le_one (u i)))
    · push_cast at hq ⊢
      linarith
  · obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := growth (q + 1) (by omega)
    refine eventually_atTop.2 ⟨N + 1, fun n hn => ?_⟩
    have p : 1 ≤ u n := (Nat.zero_le _).trans_lt (su (by omega : 0 < n))
    have hlog := Real.log_le_log (by positivity) (by exact_mod_cast hN n (by omega) : (u n : ℝ) ^ (q + 1) ≤ 2 ^ n)
    rw [Real.log_pow, Real.log_pow] at hlog
    have := Real.log_le_sub_one_of_pos (zero_lt_two (α := ℝ))
    have h0 := Real.log_nonneg (by exact_mod_cast p : (1 : ℝ) ≤ u n)
    rw [div_lt_iff₀ (by positivity)] at hq
    rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    push_cast at hlog hq
    nlinarith
