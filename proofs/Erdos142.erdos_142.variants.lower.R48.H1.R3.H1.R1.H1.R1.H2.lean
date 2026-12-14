import OMAReductions.R_Erdos142_erdos_142_variants_lower_R48_H1_R3_H1_R1_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R48.H1.R3.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R48.H1.R3.H1.R1.H1.R1
-- Credit: @MatEE404
-- H2 := if B lies in [2^m, 2^(m+L)) and each dyadic block [2^t, 2^(t+1)) holds at most 2^t delta
-- elements of B, then the sum of 1/n over B is at most L delta.
-- Proof: group B by t = log2 n (which lies in [m, m+L)); the elements with log2 n = t lie in
-- the block [2^t, 2^(t+1)), so their reciprocals sum to at most (2^t delta) / 2^t = delta.

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R48_H1_R3_H1_R1_H1_R1.H2 := by
  intro m L δ hδ B hB hblk
  have hmaps : ∀ n ∈ B, Nat.log 2 n ∈ Finset.Ico m (m + L) := by
    intro n hn
    have h := mem_Ico.mp (hB hn)
    have hn0 : n ≠ 0 := by
      have := Nat.one_le_two_pow (n := m)
      omega
    exact mem_Ico.mpr ⟨Nat.le_log_of_pow_le (by norm_num) h.1, Nat.log_lt_of_lt_pow hn0 h.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ t ∈ Finset.Ico m (m + L), ∑ n ∈ B with Nat.log 2 n = t, (1 : ℝ) / n
      ≤ ∑ _t ∈ Finset.Ico m (m + L), δ := by
        apply Finset.sum_le_sum
        intro t ht
        have hP : (0 : ℝ) < 2 ^ t := by positivity
        have hsub : (B.filter fun n => Nat.log 2 n = t) ⊆ B ∩ Finset.Ico (2 ^ t) (2 ^ (t + 1)) := by
          intro n hn
          obtain ⟨hnB, hlog⟩ := mem_filter.mp hn
          have hn0 : n ≠ 0 := by
            have h := mem_Ico.mp (hB hnB)
            have := Nat.one_le_two_pow (n := m)
            omega
          refine mem_inter.mpr ⟨hnB, mem_Ico.mpr ⟨?_, ?_⟩⟩
          · rw [← hlog]
            exact Nat.pow_log_le_self 2 hn0
          · rw [← hlog]
            exact Nat.lt_pow_succ_log_self (by norm_num) n
        have hcard : ((B.filter fun n => Nat.log 2 n = t).card : ℝ) ≤ (2 : ℝ) ^ t * δ :=
          le_trans (by exact_mod_cast Finset.card_le_card hsub) (hblk t ht)
        calc ∑ n ∈ B with Nat.log 2 n = t, (1 : ℝ) / n
            ≤ ∑ n ∈ B with Nat.log 2 n = t, (1 : ℝ) / 2 ^ t := by
              apply Finset.sum_le_sum
              intro n hn
              have h1 := (mem_Ico.mp (mem_inter.mp (hsub hn)).2).1
              have h2 : (2 : ℝ) ^ t ≤ n := by exact_mod_cast h1
              exact one_div_le_one_div_of_le hP h2
          _ = ((B.filter fun n => Nat.log 2 n = t).card : ℝ) * (1 / 2 ^ t) := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ ((2 : ℝ) ^ t * δ) * (1 / 2 ^ t) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = δ := by field_simp
    _ = (L : ℝ) * δ := by
        rw [sum_const, Nat.card_Ico, show m + L - m = L by omega, nsmul_eq_mul]
