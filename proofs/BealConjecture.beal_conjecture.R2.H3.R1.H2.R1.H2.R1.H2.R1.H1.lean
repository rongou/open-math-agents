import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

open Nat ZMod in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro v m t hv hm hc h5t d heq
  set q := m * (2 * v ^ 3 + d * (2 * v ^ 2 + d * (v + 5 * m)))
  have h25 : 5 * t ^ 3 = 5 * v ^ 4 + 125 * q := by rw [← heq]; dsimp [d, q]; ring
  have : 0 < q := by dsimp [q]; positivity
  have hpr : ∀ p, p.Prime → p ∣ t → p % 5 = 1 := fun p hp hpt => by
    have : Fact p.Prime := ⟨hp⟩
    let z a := natCast_eq_zero_iff a p
    have heqZ := congrArg (Nat.cast : ℕ → ZMod p) heq
    simp [(z t).2 hpt] at heqZ
    set a : ZMod p := ↑v; set b : ZMod p := ↑d
    have h5 : (a + b) ^ 5 = a ^ 5 := by linear_combination b * heqZ
    have hd0 : b ≠ 0 := fun hd => by
      rcases (by simpa [hd] using heqZ : ((5 : ℕ) : ZMod p) = 0 ∨ a ^ 4 = 0) with h | h
      · exact h5t (((prime_five.dvd_iff_eq hp.ne_one).1 ((z 5).1 h)).symm ▸ hpt)
      · exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd ((z d).1 hd) ((z v).1 (eq_zero_of_pow_eq_zero h)))
    have hv0 : a ≠ 0 := fun h => hd0 (eq_zero_of_pow_eq_zero (by simpa [h] using h5 : b ^ 5 = 0))
    have hx5 : (1 + b / a) ^ 5 = 1 := by field_simp [hv0]; linear_combination h5
    have : 5 ∣ p - 1 := ((prime_five.dvd_iff_eq (mt orderOf_eq_one_iff.1 fun h =>
      hd0 (by simpa [hv0] using h))).1
      (orderOf_dvd_of_pow_eq_one hx5)).symm ▸ orderOf_dvd_card_sub_one (fun h : 1 + b / a = 0 => by simp [h] at hx5)
    have := hp.two_le; omega
  have := (by decide : ∀ a < 5, ∀ b < 5, a ≠ 0 → a ^ 3 % 5 = b ^ 4 % 5 → a = 1)
    (t % 5) (by omega) (v % 5) (by omega) (by omega) (by rw [← pow_mod, ← pow_mod]; omega)
  have : ¬2 ∣ t := fun h => by have := hpr 2 prime_two h; omega
  have : t ≠ 1 := by rintro rfl; simp at h25; omega
  exact ⟨by omega, hpr, by omega, by omega⟩
