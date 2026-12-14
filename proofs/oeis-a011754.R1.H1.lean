import OMAReductions.R_oeis_a011754_R1

namespace OMA.P_oeis_a011754_R1_H1

open Filter Topology

theorem main_proof : OMA.R_oeis_a011754_R1.H1 := by
  unfold OMA.R_oeis_a011754_R1.H1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlow : ∀ᶠ n : ℕ in atTop,
      Real.log 3 / Real.log 2 ≤ ((Nat.digits 2 (3 ^ n)).length : ℝ) / (n : ℝ) := by
    refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have h3ne : 3 ^ n ≠ 0 := by positivity
    have hlen : (Nat.digits 2 (3 ^ n)).length = Nat.log 2 (3 ^ n) + 1 :=
      Nat.digits_len 2 (3 ^ n) (by decide) h3ne
    have hlt_nat : 3 ^ n < 2 ^ (Nat.log 2 (3 ^ n) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) (3 ^ n)
    have hlt_real : ((3 : ℝ) ^ n) < (2 : ℝ) ^ (Nat.log 2 (3 ^ n) + 1) := by
      exact_mod_cast hlt_nat
    have hlog : Real.log ((3 : ℝ) ^ n) < Real.log ((2 : ℝ) ^ (Nat.log 2 (3 ^ n) + 1)) :=
      Real.log_lt_log (by positivity) hlt_real
    rw [Real.log_pow, Real.log_pow] at hlog
    have hlen_r : ((Nat.digits 2 (3 ^ n)).length : ℝ) = ((Nat.log 2 (3 ^ n) + 1 : ℕ) : ℝ) := by
      exact_mod_cast hlen
    rw [hlen_r]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hlog2_pos hn_pos]
    nlinarith
  have hhigh : ∀ᶠ n : ℕ in atTop,
      ((Nat.digits 2 (3 ^ n)).length : ℝ) / (n : ℝ) ≤
        Real.log 3 / Real.log 2 + 1 / (n : ℝ) := by
    refine eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
    have h3ne : 3 ^ n ≠ 0 := by positivity
    have hlen : (Nat.digits 2 (3 ^ n)).length = Nat.log 2 (3 ^ n) + 1 :=
      Nat.digits_len 2 (3 ^ n) (by decide) h3ne
    have hle_nat : 2 ^ Nat.log 2 (3 ^ n) ≤ 3 ^ n :=
      Nat.pow_log_le_self 2 h3ne
    have hle_real : (2 : ℝ) ^ Nat.log 2 (3 ^ n) ≤ (3 : ℝ) ^ n := by
      exact_mod_cast hle_nat
    have hlog : Real.log ((2 : ℝ) ^ Nat.log 2 (3 ^ n)) ≤ Real.log ((3 : ℝ) ^ n) :=
      Real.log_le_log (by positivity) hle_real
    rw [Real.log_pow, Real.log_pow] at hlog
    have hlen_r : ((Nat.digits 2 (3 ^ n)).length : ℝ) = (Nat.log 2 (3 ^ n) : ℝ) + 1 := by
      rw [hlen, Nat.cast_add, Nat.cast_one]
    rw [hlen_r, add_div]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv : (Nat.log 2 (3 ^ n) : ℝ) / (n : ℝ) ≤ Real.log 3 / Real.log 2 := by
      rw [div_le_div_iff₀ hn_pos hlog2_pos]
      nlinarith
    linarith
  have ht_high : Tendsto (fun n : ℕ => Real.log 3 / Real.log 2 + 1 / (n : ℝ)) atTop
      (𝓝 (Real.log 3 / Real.log 2)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := Real.log 3 / Real.log 2)).add
        tendsto_one_div_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_high hlow hhigh

end OMA.P_oeis_a011754_R1_H1

theorem OMA.solution : OMA.R_oeis_a011754_R1.H1 :=
  OMA.P_oeis_a011754_R1_H1.main_proof
