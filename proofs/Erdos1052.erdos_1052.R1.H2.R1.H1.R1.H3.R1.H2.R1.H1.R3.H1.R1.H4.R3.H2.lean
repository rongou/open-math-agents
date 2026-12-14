import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H4_R3
-- adapted from proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R3.H1.R1.H2.R3.H2.lean by @KirAnRumyantsev1

open Erdos1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H4_R3.H2 := by
  intro n hn
  have hnpos : 0 < n := hn.2
  have hn1 : n ≠ 1 := by
    rintro rfl
    simp [IsUnitaryPerfect, properUnitaryDivisors] at hn
  have hn2 : 2 ≤ n := by omega
  have hnot : ¬ IsPrimePow n := by
    intro hp
    have hsub : properUnitaryDivisors n ⊆ {1} := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hrange, hdvd, hcop⟩
      have hdpos := (Finset.mem_Ico.mp hrange).1
      have hdlt := (Finset.mem_Ico.mp hrange).2
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have hsplit : n ∣ d ∨ n ∣ n / d :=
        (hcop.isPrimePow_dvd_mul hp).mp (by rw [hmul])
      rcases hsplit with hd' | hq
      · exact (hdlt.not_ge (Nat.le_of_dvd hdpos hd')).elim
      · have hqpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hnpos hdvd) hdpos
        have hle := Nat.le_of_dvd hqpos hq
        rw [Finset.mem_singleton]
        by_contra hne
        have hlt : n / d < d * (n / d) := by
          simpa only [one_mul] using
            Nat.mul_lt_mul_of_pos_right (show 1 < d by omega) hqpos
        omega
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun d _ _ => Nat.zero_le d)
    change (∑ d ∈ properUnitaryDivisors n, d) ≤ ∑ d ∈ ({1} : Finset ℕ), d at hsum
    rw [hn.1, Finset.sum_singleton] at hsum
    omega
  exact ⟨Finset.one_lt_card_iff_nontrivial.mpr
    ((Nat.not_isPrimePow_iff_nontrivial_of_two_le hn2).mp hnot),
    fun hp => hnot hp.isPrimePow⟩
