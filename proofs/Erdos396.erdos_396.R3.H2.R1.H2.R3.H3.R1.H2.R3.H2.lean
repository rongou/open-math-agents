import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R3

-- Credit: @futurum-dev
/-! A prime larger than the window length divides at most one window term. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R3.H2 := by
  intro p k n B hp hkp hkn hB
  by_cases h : ∃ i ≤ k, p ∣ n-i
  · obtain ⟨i, hi, hd⟩ := h
    rw [Finset.sum_eq_single i]
    · exact hB i hi
    · intro j hj hne
      apply padicValNat.eq_zero_of_not_dvd
      intro hjd
      have hj' := Finset.mem_range.mp hj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hjd hd)
        omega
      · have := Nat.le_of_dvd (by omega) (Nat.dvd_sub hd hjd)
        omega
    · exact fun hn => (hn (Finset.mem_range.mpr (by omega))).elim
  · rw [Finset.sum_eq_zero (fun i hi => padicValNat.eq_zero_of_not_dvd
      (fun hd => h ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), hd⟩))]
    omega
