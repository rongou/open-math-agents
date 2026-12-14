import OMAReductions.R_Erdos78_erdos_78_variants_li_R3

open Filter Real ComplexityTheory

theorem OMA.solution :
    OMA.R_Erdos78_erdos_78_variants_li_R3.H1 := by
  rintro ⟨C, hC, adj, hpoly, hev⟩
  refine ⟨(C : ℝ), by exact_mod_cast hC, adj, hpoly, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hlog3_le : (Nat.log 3 n : ℝ) ≤ Real.log (n : ℝ) := by
    have hpow : (3 : ℝ) ^ Nat.log 3 n ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 3 (by omega)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have h1 : 1 ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact Real.exp_one_lt_three.le
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 3 n)]
  have hpow_le : (Nat.log 3 n ^ C : ℕ) ≤ ⌈(Real.log (n : ℝ)) ^ (C : ℝ)⌉₊ := by
    have hR : ((Nat.log 3 n ^ C : ℕ) : ℝ) ≤ (Real.log (n : ℝ)) ^ (C : ℝ) := by
      rw [Real.rpow_natCast]
      push_cast
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hlog3_le C
    exact Nat.le_ceil _ |> fun hc => by exact_mod_cast hR.trans hc
  exact ⟨hn.1.mono hpow_le, hn.2.mono hpow_le⟩
