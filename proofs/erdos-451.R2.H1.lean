import OMAReductions.R_erdos_451_R2

/-!
# Proof of `erdos-451.R2.H1`: natural-exponent growth bounds to real-exponent growth bounds

Given `f : ℕ → ℕ` satisfying `leastGood k (f k)` for all `k ≥ 1`, `∀ m > 0, ∀ᶠ k, f k ^ m < 2 ^ k`,
and `∀ d : ℕ, ∀ᶠ k, k ^ d < f k`:
1. For any real `ε > 0`, pick a positive natural `m > Real.log 2 / ε`. Eventually `f k ^ m < 2 ^ k`
   and `2 ^ k = exp (k * log 2) ≤ exp (m * ε * k) = (exp (ε * k)) ^ m`, whence `(f k : ℝ) < exp (ε * k)`.
2. For any real `d > 0`, pick a natural `n ≥ d`. Eventually `k ≥ 1` and `k ^ n < f k`, whence
   `(k : ℝ) ^ d ≤ (k : ℝ) ^ (n : ℝ) = (k : ℝ) ^ n < f k`.
-/

theorem OMA.solution : OMA.R_erdos_451_R2.H1 := by
  rintro ⟨f, hlg, hup, hlo⟩
  refine ⟨f, hlg, ?_, ?_⟩
  · intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (Real.log 2 / ε)
    have hmpos : 0 < m := by
      have hpos : 0 < Real.log 2 / ε := div_pos (Real.log_pos one_lt_two) hε
      have hm0 : (0 : ℝ) < (m : ℝ) := hpos.trans hm
      exact_mod_cast hm0
    filter_upwards [hup m hmpos] with k hk
    have hpow : (f k : ℝ) ^ m < (2 : ℝ) ^ k := by exact_mod_cast hk
    have h2le : (2 : ℝ) ^ k ≤ (Real.exp (ε * (k : ℝ))) ^ m := by
      rw [← Real.exp_nat_mul]
      have hlog : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
      rw [hlog, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hmul : Real.log 2 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have hlt : (f k : ℝ) ^ m < (Real.exp (ε * (k : ℝ))) ^ m := lt_of_lt_of_le hpow h2le
    by_contra hge
    push Not at hge
    have hbad : (Real.exp (ε * (k : ℝ))) ^ m ≤ (f k : ℝ) ^ m :=
      pow_le_pow_left₀ (Real.exp_pos _).le hge m
    linarith
  · intro d hd
    obtain ⟨n, hn⟩ := exists_nat_ge d
    filter_upwards [hlo n, Filter.eventually_ge_atTop 1] with k hk hk1
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hrpow : (k : ℝ) ^ d ≤ (k : ℝ) ^ (n : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1 hn
    rw [Real.rpow_natCast] at hrpow
    have hlt : (k : ℝ) ^ n < (f k : ℝ) := by exact_mod_cast hk
    exact lt_of_le_of_lt hrpow hlt
