import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1
import Mathlib

-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1.H1 := by
  intro a b s t ha hb _ _ hs ht h
  have hd : a + b ∣ a ^ 3 + b ^ 3 := Int.ofNat_dvd.1 ⟨(a : ℤ) ^ 2 - a * b + b ^ 2, by push_cast; ring⟩
  exact fermatLastTheoremThree a b (s * t) (by omega) (by omega)
    (mul_ne_zero (by rintro rfl; simp at hs; omega) (by omega))
    (by rw [mul_pow, ← hs, ← h, Nat.mul_div_cancel' hd])
