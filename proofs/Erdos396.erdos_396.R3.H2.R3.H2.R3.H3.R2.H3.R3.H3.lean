import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R2_H3_R3

-- Shorter proof: ported from the twin step Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R3.H3.R3.H3 (identical hypothesis statement).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R2_H3_R3.H3 := by
  intro k n p m hp hkn hkp hbound
  -- two distinct indices in range cannot both give multiples of p
  have key : ∀ i j : ℕ, i ≤ k → j ≤ k → i < j → p ∣ n - i → p ∣ n - j → False := by
    intro i j hi hj hij hdi hdj
    have hd : p ∣ (n - i) - (n - j) := Nat.dvd_sub hdi hdj
    have he : (n - i) - (n - j) = j - i := by omega
    rw [he] at hd
    have hle : p ≤ j - i := Nat.le_of_dvd (by omega) hd
    omega
  by_cases hex : ∃ j ∈ Finset.range (k + 1), p ∣ n - j
  · obtain ⟨j, hj, hdj⟩ := hex
    have hjk : j ≤ k := by simpa [Nat.lt_succ_iff] using hj
    rw [Finset.sum_eq_single_of_mem j hj]
    · exact hbound j hjk hdj
    · intro i hi hij
      have hik : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
      apply padicValNat.eq_zero_of_not_dvd
      intro hdi
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · exact key i j hik hjk h hdi hdj
      · exact key j i hjk hik h hdj hdi
  · push_neg at hex
    have : ∀ i ∈ Finset.range (k + 1), padicValNat p (n - i) = 0 :=
      fun i hi => padicValNat.eq_zero_of_not_dvd (hex i hi)
    rw [Finset.sum_eq_zero this]
    exact Nat.zero_le _
