import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H1_R1_H1_R3

-- Every p ∈ S is odd, so 2 ^ #S divides ∏ (1 + p), which divides 2 ^ (a + 1) * (c * ∏ p)
-- with c * ∏ p odd.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H1_R1_H1_R3.H1 := by
  intro c a S hc ha hS heq
  have h (p) (hp : p ∈ S) : p % 2 = 1 := (hS p hp).1.eq_two_or_odd.resolve_left fun h =>
    (hS p hp).2 (h ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a ≠ 0)) c)
  have := (Finset.prod_dvd_prod_of_dvd (fun _ => 2) _ fun p hp => by have := h p hp; omega).trans (Dvd.intro_left _ heq)
  rw [Finset.prod_const, show 2 * (2 ^ a * c) * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) by ring] at this
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 ((Nat.Coprime.pow_left _ (Nat.Coprime.mul_right
    (Nat.coprime_two_left.2 hc) (Nat.Coprime.prod_right fun p hp => Nat.coprime_two_left.2 (Nat.odd_iff.2 (h p hp))))).dvd_of_dvd_mul_right this)
