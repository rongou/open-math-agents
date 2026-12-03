import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3_H3_R2

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R3.H3.R2.H3: hypothesis H3 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R3.H3.R2
-- Credit: @altock
-- H3 := ∀ k n p m : ℕ, p.Prime → k < n → k + 1 < p →     (∀ i ≤ k, p ∣ n - i → padicValNat p (n - i) ≤ m) →     ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ m
--
-- Among the k + 1 consecutive numbers n - k, ..., n, a number p > k + 1 divides at most one:
-- if it divided two of them it would divide their difference, which is positive and at most k.
-- So at most one term of the sum is nonzero, and that term is at most m by hypothesis.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3_H3_R2.H3 := by
  intro k n p m _ hkn hkp h
  by_cases hex : ∃ i, i ≤ k ∧ p ∣ n - i
  · obtain ⟨i, hik, hdi⟩ := hex
    have hzero : ∀ j ∈ Finset.range (k + 1), j ≠ i → padicValNat p (n - j) = 0 := by
      intro j hj hne
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      apply padicValNat.eq_zero_of_not_dvd
      intro hdj
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hd : p ∣ (n - j) - (n - i) := Nat.dvd_sub hdj hdi
        have he : (n - j) - (n - i) = i - j := by omega
        rw [he] at hd
        have hle : p ≤ i - j := Nat.le_of_dvd (by omega) hd
        omega
      · have hd : p ∣ (n - i) - (n - j) := Nat.dvd_sub hdi hdj
        have he : (n - i) - (n - j) = j - i := by omega
        rw [he] at hd
        have hle : p ≤ j - i := Nat.le_of_dvd (by omega) hd
        omega
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (Nat.lt_succ_of_le hik)) hzero]
    exact h i hik hdi
  · have hzero : ∀ j ∈ Finset.range (k + 1), padicValNat p (n - j) = 0 := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact padicValNat.eq_zero_of_not_dvd (fun hd => hex ⟨j, hjk, hd⟩)
    rw [Finset.sum_eq_zero hzero]
    exact Nat.zero_le m
