import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9_H1_R3_H1_R1_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R9.H1.R3.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R9.H1.R3.H1.R1.H1.R1
-- Credit: @MatEE404
-- H2 := if each dyadic block [2^j, 2^(j+1)) holds at most 2^j D / (j+1)^2 elements of A, then
-- the sum of 1/n over A is at most 2 D.
-- Proof: drop n = 0 (its term is 0), group the rest by j = log2 n; block j contributes at most
-- D / (j+1)^2, and the sum of 1/(j+1)^2 is at most pi^2/6 < 2.

open Finset Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R3_H1_R1_H1_R1.H2 := by
  intro D hD A hblk
  rw [← Finset.sum_erase A (by simp : (1 : ℝ) / ((0 : ℕ) : ℝ) = 0)]
  set A' := A.erase 0 with hA'
  set T := A'.sup id + 1 with hT
  have hmaps : ∀ n ∈ A', Nat.log 2 n ∈ Finset.range T := by
    intro n hn
    have h1 : n ≤ A'.sup id := Finset.le_sup (f := id) hn
    have h2 := Nat.log_le_self 2 n
    exact mem_range.mpr (by omega)
  have hz : ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + 1) ^ 2 ≤ 2 := by
    have h1 := sum_le_hasSum (Finset.range (T + 1)) (fun i _ => by positivity) hasSum_zeta_two
    rw [Finset.sum_range_succ'] at h1
    have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ 2 = 0 := by simp
    rw [h0, add_zero] at h1
    push_cast at h1
    have hpi := Real.pi_lt_d2
    have hpi0 := Real.pi_pos
    have : π ^ 2 / 6 ≤ 2 := by nlinarith
    linarith
  have hfib : ∀ t ∈ Finset.range T,
      ∑ n ∈ A' with Nat.log 2 n = t, (1 : ℝ) / n ≤ D * (1 / ((t : ℝ) + 1) ^ 2) := by
    intro t _
    have hP : (0 : ℝ) < 2 ^ t := by positivity
    have hsub : (A'.filter fun n => Nat.log 2 n = t) ⊆ A ∩ Finset.Ico (2 ^ t) (2 ^ (t + 1)) := by
      intro n hn
      obtain ⟨hnA, hlog⟩ := mem_filter.mp hn
      have hn0 : n ≠ 0 := Finset.ne_of_mem_erase hnA
      refine mem_inter.mpr ⟨Finset.mem_of_mem_erase hnA, mem_Ico.mpr ⟨?_, ?_⟩⟩
      · rw [← hlog]
        exact Nat.pow_log_le_self 2 hn0
      · rw [← hlog]
        exact Nat.lt_pow_succ_log_self (by norm_num) n
    have hcard : ((A'.filter fun n => Nat.log 2 n = t).card : ℝ)
        ≤ (2 : ℝ) ^ t * D / ((t : ℝ) + 1) ^ 2 :=
      le_trans (by exact_mod_cast Finset.card_le_card hsub) (hblk t)
    calc ∑ n ∈ A' with Nat.log 2 n = t, (1 : ℝ) / n
        ≤ ∑ n ∈ A' with Nat.log 2 n = t, (1 : ℝ) / 2 ^ t := by
          apply Finset.sum_le_sum
          intro n hn
          have h1 := (mem_Ico.mp (mem_inter.mp (hsub hn)).2).1
          have h2 : (2 : ℝ) ^ t ≤ n := by exact_mod_cast h1
          exact one_div_le_one_div_of_le hP h2
      _ = ((A'.filter fun n => Nat.log 2 n = t).card : ℝ) * (1 / 2 ^ t) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ((2 : ℝ) ^ t * D / ((t : ℝ) + 1) ^ 2) * (1 / 2 ^ t) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = D * (1 / ((t : ℝ) + 1) ^ 2) := by field_simp
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ t ∈ Finset.range T, ∑ n ∈ A' with Nat.log 2 n = t, (1 : ℝ) / n
      ≤ ∑ t ∈ Finset.range T, D * (1 / ((t : ℝ) + 1) ^ 2) := Finset.sum_le_sum hfib
    _ = D * ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + 1) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ D * 2 := mul_le_mul_of_nonneg_left hz hD
    _ = 2 * D := by ring
