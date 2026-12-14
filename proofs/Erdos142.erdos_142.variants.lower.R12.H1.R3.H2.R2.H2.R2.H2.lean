import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R3_H2_R2_H2_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R12.H1.R3.H2.R2.H2.R2.H2: take the largest j with 2^(j^C) at most N; then log N is below (j+1)^C, and (j+1)^(4C) is below 2^j once j is large
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R3_H2_R2_H2_R2.H2 := by
  have main : ∀ C J : ℕ, 1 ≤ C → ∀ᶠ N : ℕ in Filter.atTop, ∃ j ≥ J,
      2 ^ (j ^ C) ≤ N ∧ Real.log (N : ℝ) ^ 4 < (2 : ℝ) ^ j := by
    intro C J hC
    have hlim := tendsto_pow_const_div_const_pow_of_one_lt (4 * C) (by norm_num : (1 : ℝ) < 2)
    have hev : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (4 * C) / (2 : ℝ) ^ n < 1 / 2 :=
      hlim.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp hev
    obtain ⟨K, hK⟩ : ∃ K : ℕ, K = max (max J n0) 1 := ⟨_, rfl⟩
    have hKJ : J ≤ K := by
      rw [hK]
      exact le_trans (le_max_left _ _) (le_max_left _ _)
    have hKn : n0 ≤ K := by
      rw [hK]
      exact le_trans (le_max_right _ _) (le_max_left _ _)
    have hK1 : 1 ≤ K := by
      rw [hK]
      exact le_max_right _ _
    rw [Filter.eventually_atTop]
    refine ⟨2 ^ (K ^ C), ?_⟩
    intro N hN
    have hself : ∀ a : ℕ, a < 2 ^ (a ^ C) := by
      intro a
      rcases Nat.eq_zero_or_pos a with h | h
      · rw [h]
        exact pow_pos (by norm_num) _
      · have h1 : a ^ 1 ≤ a ^ C := Nat.pow_le_pow_right h hC
        rw [pow_one] at h1
        have h2 : a ^ C < 2 ^ (a ^ C) := by
          first
            | exact Nat.lt_two_pow_self
            | exact Nat.lt_two_pow_self _
        omega
    obtain ⟨j, hj⟩ : ∃ j : ℕ, j = Nat.findGreatest (fun i => 2 ^ (i ^ C) ≤ N) N := ⟨_, rfl⟩
    have hKN : K ≤ N := le_trans (le_of_lt (hself K)) hN
    have hPj : 2 ^ (j ^ C) ≤ N := by
      rw [hj]
      exact Nat.findGreatest_spec (P := fun i => 2 ^ (i ^ C) ≤ N) hKN hN
    have hKj : K ≤ j := by
      rw [hj]
      exact Nat.le_findGreatest (P := fun i => 2 ^ (i ^ C) ≤ N) hKN hN
    have hjN : j < N := lt_of_lt_of_le (hself j) hPj
    have hnot : N < 2 ^ ((j + 1) ^ C) := by
      by_contra hcon
      push_neg at hcon
      have h1 : j + 1 ≤ Nat.findGreatest (fun i => 2 ^ (i ^ C) ≤ N) N :=
        Nat.le_findGreatest (P := fun i => 2 ^ (i ^ C) ≤ N) hjN hcon
      rw [← hj] at h1
      omega
    refine ⟨j, le_trans hKJ hKj, hPj, ?_⟩
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
      have h : 1 ≤ N := le_trans hK1 hKN
      exact_mod_cast h
    have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have hlt : (N : ℝ) < (2 : ℝ) ^ ((j + 1) ^ C) := by exact_mod_cast hnot
    have hlog1 : Real.log (N : ℝ) < ((j + 1 : ℕ) : ℝ) ^ C := by
      have h1 : Real.log (N : ℝ) < Real.log ((2 : ℝ) ^ ((j + 1) ^ C)) :=
        Real.log_lt_log (by linarith) hlt
      rw [Real.log_pow] at h1
      have h2 : Real.log 2 ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      have h3 : (0 : ℝ) ≤ (((j + 1) ^ C : ℕ) : ℝ) := Nat.cast_nonneg _
      have h4 : (((j + 1) ^ C : ℕ) : ℝ) * Real.log 2 ≤ (((j + 1) ^ C : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left h2 h3
      push_cast at h1 h4 ⊢
      linarith
    have hpow4 : Real.log (N : ℝ) ^ 4 < (((j + 1 : ℕ) : ℝ) ^ C) ^ 4 := by
      first
        | exact pow_lt_pow_left₀ hlog1 hlog0 (by norm_num)
        | exact pow_lt_pow_left hlog1 hlog0 (by norm_num)
    have hn := hn0 (j + 1) (by omega)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
    rw [div_lt_iff₀ h2pos] at hn
    have e1 : (1 / 2 : ℝ) * (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ j := by
      rw [pow_succ]
      ring
    have e2 : (((j + 1 : ℕ) : ℝ) ^ C) ^ 4 = ((j + 1 : ℕ) : ℝ) ^ (4 * C) := by
      rw [← pow_mul, mul_comm]
    rw [e1] at hn
    rw [e2] at hpow4
    exact lt_trans hpow4 hn
  intro C J
  rcases Nat.eq_zero_or_pos C with hC | hC
  · rw [hC]
    refine (main 1 (max J 1) le_rfl).mono ?_
    rintro N ⟨j, hj, h1, h2⟩
    refine ⟨j, le_trans (le_max_left _ _) hj, ?_, h2⟩
    have hj1 : 1 ≤ j := le_trans (le_max_right _ _) hj
    have h3 : 2 ^ (j ^ 0) ≤ 2 ^ (j ^ 1) :=
      Nat.pow_le_pow_right (by norm_num) (by rw [pow_zero, pow_one]; exact hj1)
    exact le_trans h3 h1
  · exact main C J hC
