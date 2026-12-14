import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
# The fork has exactly three prime factors, so at most three of them are ≡ 5 (mod 13); this contradicts T ≥ 4. The set is empty, so the bound holds with M = K = 0.
-/

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro c hc hpow
  refine ⟨0, 0, ?_⟩
  intro a S
  dsimp only
  intro ha ht card box hp bal
  apply Nat.le_zero.mpr
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro q hq ⟨qf, s, o, k, oodd, qo, hs, hlt, six, k1, ks, above, np, sf, fork, hall, mrs, kk, x1, x2, y1, g, c4⟩
  have h := g.trans (Finset.card_filter_le _ _)
  rw [x2] at h
  omega
