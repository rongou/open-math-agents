import FormalConjectures.OEIS.«189286»

/-! Shorter proof of `OeisA189286.conjecture_2`. -/

open Filter Topology Finset OeisA189286

theorem OMA.solution : type_of% @OeisA189286.conjecture_2 := by
  have ha : ∀ n : ℕ, 1 ≤ n →
      (64 : ℝ) ^ n / (12 * (n : ℝ) ^ 2) ≤ a n ∧ (a n : ℝ) ≤ 2 * 64 ^ n := by
    intro n hn
    let T (k : ℕ) : ℕ := (6 * k).choose (3 * k) * (3 * k).choose k
    let S := ∑ k ∈ range (n + 1), T k * T (n - k)
    have hae : (a n : ℝ) = (S : ℝ) / ((2 * (n : ℝ) - 1) * ((3 * n).choose n : ℝ)) := by
      have : a n = (S : ℚ) / ((2 * (n : ℚ) - 1) * ((3 * n).choose n : ℚ)) := by
        simp [a, tTerm, S, T]
      rw [this]; push_cast; rfl
    have hc : (0 : ℝ) < (3 * n).choose n := by exact_mod_cast Nat.choose_pos (by omega)
    have hz : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hd : (0 : ℝ) < (2 * (n : ℝ) - 1) * ((3 * n).choose n : ℝ) := mul_pos (by linarith) hc
    rw [hae]; constructor
    · have hS : ((6 * n).choose (3 * n) : ℝ) * (3 * n).choose n ≤ S := by
        exact_mod_cast (show T n ≤ S from by
          simpa [T] using single_le_sum (f := fun k => T k * T (n - k))
            (fun _ _ => Nat.zero_le _) (self_mem_range_succ n))
      have hC : (64 : ℝ) ^ n ≤ (6 * n + 1) * (6 * n).choose (3 * n) := by
        exact_mod_cast (show 64 ^ n ≤ (6 * n + 1) * (6 * n).choose (3 * n) by
          have := Nat.four_pow_le_two_mul_add_one_mul_central_binom (3 * n)
          rw [show (4 : ℕ) ^ (3 * n) = 64 ^ n by rw [pow_mul]; norm_num,
            show 2 * (3 * n) = 6 * n by omega] at this
          exact this)
      have h1 : (64 : ℝ) ^ n / (12 * (n : ℝ) ^ 2) ≤ ((6 * n).choose (3 * n) : ℝ) / (2 * n - 1) := by
        rw [div_le_div_iff₀ (by positivity) (by linarith)]
        have : (6 * (n : ℝ) + 1) * (2 * n - 1) ≤ 12 * n ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ (6 * n).choose (3 * n))]
      exact h1.trans (by rw [div_le_div_iff₀ (by linarith) hd]; nlinarith)
    · rw [div_le_iff₀ hd]
      have hS : S ≤ (n + 1) * (64 ^ n * (3 * n).choose n) := by
        refine (sum_le_sum (g := fun _ => 64 ^ n * (3 * n).choose n) fun k hk => ?_).trans_eq (by simp)
        have hk' : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
        have h1 : (6 * k).choose (3 * k) * (6 * (n - k)).choose (3 * (n - k)) ≤ 64 ^ n :=
          (Nat.mul_le_mul (Nat.choose_le_two_pow _ _) (Nat.choose_le_two_pow _ _)).trans_eq
            (by rw [← pow_add, show 6 * k + 6 * (n - k) = 6 * n by omega, pow_mul]; norm_num)
        have h2 : (3 * k).choose k * (3 * (n - k)).choose (n - k) ≤ (3 * n).choose n := by
          rw [show 3 * n = 3 * k + 3 * (n - k) by omega, Nat.add_choose_eq]
          exact single_le_sum (f := fun p : ℕ × ℕ => (3 * k).choose p.1 * (3 * (n - k)).choose p.2)
            (fun _ _ => Nat.zero_le _)
            (show (k, n - k) ∈ HasAntidiagonal.antidiagonal n from
              HasAntidiagonal.mem_antidiagonal.2 (show k + (n - k) = n by omega))
        simpa [T, mul_mul_mul_comm] using Nat.mul_le_mul h1 h2
      have hSr : (S : ℝ) ≤ (n + 1) * (64 ^ n * (3 * n).choose n) := by exact_mod_cast hS
      nlinarith [show (0 : ℝ) ≤ 64 ^ n * (3 * n).choose n by positivity]
  have rt : ∀ c : ℝ, 0 < c → Tendsto (fun n : ℕ => c ^ (1 / (n : ℝ))) atTop (𝓝 1) := fun c hc => by
    have := ((Real.continuous_const_rpow hc.ne').tendsto 0).comp tendsto_one_div_atTop_nhds_zero_nat
    rwa [Real.rpow_zero] at this
  have hq : ∀ n : ℕ, 1 ≤ n → ((64 : ℝ) ^ n) ^ (1 / (n : ℝ)) = 64 := fun n hn => by
    rw [one_div]; exact Real.pow_rpow_inv_natCast (by norm_num) (by omega)
  have hL : Tendsto (fun n : ℕ => 64 / ((12 : ℝ) ^ (1 / (n : ℝ)) *
      ((n : ℝ) ^ (1 / (n : ℝ))) ^ 2)) atTop (𝓝 64) := by
    have := (tendsto_const_nhds (x := (64 : ℝ))).div
      ((rt 12 (by norm_num)).mul ((tendsto_rpow_div.comp tendsto_natCast_atTop_atTop).pow 2)) (by norm_num)
    rwa [show (64 : ℝ) / (1 * 1 ^ 2) = 64 by norm_num] at this
  have hU : Tendsto (fun n : ℕ => (2 : ℝ) ^ (1 / (n : ℝ)) * 64) atTop (𝓝 64) := by
    have := (rt 2 (by norm_num)).mul_const (64 : ℝ); rwa [one_mul] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hz : (0 : ℝ) < n := by exact_mod_cast hn
    refine (le_of_eq ?_).trans (Real.rpow_le_rpow (by positivity) (ha n hn).1 (by positivity))
    rw [Real.div_rpow (by positivity) (by positivity), hq n hn,
      Real.mul_rpow (by norm_num) (by positivity)]
    congr 2
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hz.le,
      ← Real.rpow_mul hz.le, mul_comm]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    refine (Real.rpow_le_rpow ((by positivity : (0 : ℝ) ≤ _).trans (ha n hn).1)
      (ha n hn).2 (by positivity)).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by norm_num) (by positivity), hq n hn]
