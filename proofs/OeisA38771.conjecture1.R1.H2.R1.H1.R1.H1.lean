import OMAReductions.R_OeisA38771_conjecture1_R1_H2_R1_H1_R1

-- Step OeisA38771.conjecture1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction OeisA38771.conjecture1.R1.H2.R1.H1.R1
-- Credit: @absane

/-!
Given `ε > 0`, pick a natural `k > 1 / ε`, so `k ≥ 1` and `1 ≤ k * ε`. For every `N` the
hypothesis yields `n ≥ N` and primes `q, r` with `k * (q * r) ≤ (k + 1) * p_n ^ 2`; then
`k * (q * r) ≤ (k + 1) * p_n ^ 2 ≤ k * ((1 + ε) * p_n ^ 2)`, and dividing by `k > 0` gives the
real bound. This holds for arbitrarily large `n`, i.e. frequently along `atTop`.
-/

theorem OMA.solution : OMA.R_OeisA38771_conjecture1_R1_H2_R1_H1_R1.H1 := by
  intro h ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := by exact_mod_cast hk0
  have hkε : 1 ≤ (k : ℝ) * ε := by
    rw [div_lt_iff₀ hε] at hk
    linarith
  refine Filter.frequently_atTop.2 fun N => ?_
  obtain ⟨n, hn, q, r, hqr, hle⟩ := h k N hk1
  refine ⟨n, hn, q, r, hqr, ?_⟩
  have hle' : (k : ℝ) * ((q : ℝ) * r) ≤ ((k : ℝ) + 1) * (Nat.nth Nat.Prime n : ℝ) ^ 2 := by
    exact_mod_cast hle
  have hP : (0 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) ^ 2 := sq_nonneg _
  have hmul : (k : ℝ) * ((q : ℝ) * r) ≤ (k : ℝ) * ((1 + ε) * (Nat.nth Nat.Prime n : ℝ) ^ 2) := by
    nlinarith
  exact le_of_mul_le_mul_left hmul hk0
