import OMAReductions.R_Erdos408_erdos_408_parts_ii_R1_H2_R1_H2_R1

/-!
Transfer of the discrete cleared-denominator prime-variance bound from `n = ⌊x⌋₊` to
continuous `x : ℝ` with `B = 32 * M`.
-/

open Filter Finset

theorem OMA.solution : OMA.R_Erdos408_erdos_408_parts_ii_R1_H2_R1_H2_R1.H1 := by
  intro hdisc
  dsimp only at hdisc ⊢
  obtain ⟨M, N, hN16, hbound⟩ := hdisc
  refine ⟨32 * (M : ℝ), ?_⟩
  filter_upwards [eventually_ge_atTop (N : ℝ)] with x hx
  set n : ℕ := ⌊x⌋₊
  have hx_nn : 0 ≤ x := (Nat.cast_nonneg N).trans hx
  have hNn : N ≤ n := Nat.le_floor hx
  have h16n : 16 ≤ n := hN16.trans hNn
  have hn_le_x : (n : ℝ) ≤ x := Nat.floor_le hx_nn
  have hx_lt_succ : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hn16R : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h16n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le hn_pos hn_le_x
  have hx_le_sq : x ≤ (n : ℝ) ^ 2 := by nlinarith
  have hlogn_gt2 : (2 : ℝ) < Real.log (n : ℝ) := by
    have hexp2 : Real.exp 2 < (n : ℝ) := by
      have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      nlinarith [Real.exp_pos 1]
    have hlog := Real.log_lt_log (Real.exp_pos 2) hexp2
    rwa [Real.log_exp] at hlog
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlogx_ge : Real.log (n : ℝ) ≤ Real.log x := Real.log_le_log hn_pos hn_le_x
  have hlogx_gt2 : (2 : ℝ) < Real.log x := lt_of_lt_of_le hlogn_gt2 hlogx_ge
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogx_le_sq : Real.log x ≤ (Real.log (n : ℝ)) ^ 2 := by
    have h1 : Real.log x ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log hx_pos hx_le_sq
    rw [Real.log_pow] at h1
    push_cast at h1
    nlinarith
  have hlln_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos (by linarith)
  have hllx_pos : 0 < Real.log (Real.log x) := Real.log_pos (by linarith)
  have hllx_le : Real.log (Real.log x) ≤ 2 * Real.log (Real.log (n : ℝ)) := by
    have h1 : Real.log (Real.log x) ≤ Real.log ((Real.log (n : ℝ)) ^ 2) :=
      Real.log_le_log hlogx_pos hlogx_le_sq
    rw [Real.log_pow] at h1
    push_cast at h1
    exact h1
  have hllx5_le : Real.log (Real.log x) ^ 5 ≤ 32 * Real.log (Real.log (n : ℝ)) ^ 5 := by
    have hpow := pow_le_pow_left₀ hllx_pos.le hllx_le 5
    linarith [show (2 * Real.log (Real.log (n : ℝ))) ^ 5 = 32 * Real.log (Real.log (n : ℝ)) ^ 5 by ring]
  set r : ℕ → ℝ := fun p => ((if p = 2 then 1 else Erdos408.f p - 1 : ℕ) : ℝ) / Real.log p
  set w : ℕ → ℝ := fun p => Real.log p / ((p : ℝ) - 1)
  set s := Nat.primesLE n
  set μ := (∑ p ∈ s, w p * r p) / ∑ p ∈ s, w p
  set S := ∑ p ∈ s, w p * (r p - μ) ^ 2
  have hS_nn : 0 ≤ S := by
    apply Finset.sum_nonneg
    intro p hp
    have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hw_nn : 0 ≤ w p := div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    exact mul_nonneg hw_nn (sq_nonneg _)
  have hbn : S * Real.log (Real.log (n : ℝ)) ^ 5 ≤ (M : ℝ) * Real.log (n : ℝ) := hbound n hNn
  have hllx5_pos : 0 < Real.log (Real.log x) ^ 5 := pow_pos hllx_pos 5
  rw [le_div_iff₀ hllx5_pos]
  calc S * Real.log (Real.log x) ^ 5
      ≤ S * (32 * Real.log (Real.log (n : ℝ)) ^ 5) := mul_le_mul_of_nonneg_left hllx5_le hS_nn
    _ = 32 * (S * Real.log (Real.log (n : ℝ)) ^ 5) := by ring
    _ ≤ 32 * ((M : ℝ) * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left hbn (by norm_num)
    _ ≤ 32 * ((M : ℝ) * Real.log x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogx_ge (Nat.cast_nonneg M)) (by norm_num)
    _ = 32 * (M : ℝ) * Real.log x := by ring
