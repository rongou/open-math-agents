import OMAReductions.R_oeis_a014197_R1_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a014197_R1_H1_R1_H2_R1.H1 := by
  intro x hx _ h8 _ h5
  have hfactor : ∃ m : ℕ, Even m ∧ x = 4 * m := by
    obtain ⟨k, hk⟩ := h8
    exact ⟨2 * k, even_two_mul k, hk.trans (mul_assoc 4 2 k)⟩
  obtain ⟨m, hm, rfl⟩ := hfactor
  have hmpos : 0 < m := pos_of_mul_pos_right hx (Nat.zero_le 4)
  have hm5 : ¬ 5 ∣ m := fun h => h5 (dvd_mul_of_dvd_right h 4)
  have hlt : 4 * m < 5 * m := mul_lt_mul_of_pos_right (by decide) hmpos
  refine ⟨5 * m, hx.trans hlt, hlt.ne', ?_⟩
  rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 5) hm5]
  change (2 * 2) * m.totient = ((2 * 2) * m).totient
  simp only [mul_assoc, Nat.totient_two_mul_of_even (even_two_mul m),
    Nat.totient_two_mul_of_even hm]
