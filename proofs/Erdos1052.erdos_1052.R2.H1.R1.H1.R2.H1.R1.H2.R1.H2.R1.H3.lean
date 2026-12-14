import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1.H3
  refine ⟨1, ?_⟩
  intro n _hn hcong _hpos _hdiv
  dsimp only
  intro _hcard _hex
  have hmod : n.factorization 2 % 4 = 2 := hcong.1
  have hne : n.factorization 2 ≠ 0 := by omega
  have hnot : ¬ 4 ∣ n.factorization 2 := by
    intro hdvd
    obtain ⟨k, hk⟩ := hdvd
    omega
  by_cases hs : 2 ≤ (n.factorization 2).factorization 2
  · have hdvd : 2 ^ 2 ∣ n.factorization 2 := by
      rw [Nat.prime_two.pow_dvd_iff_le_factorization hne]
      exact hs
    norm_num at hdvd
    exact absurd hdvd hnot
  · omega
