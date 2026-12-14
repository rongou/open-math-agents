import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1

-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1.H3 := by
  intro a b _ _ _ _ _ _ _ hab h13 h
  rw [← h, ← ZMod.val_natCast] at h13; push_cast at h13
  obtain ⟨ha, hb⟩ := (by decide : ∀ x y : ZMod 13, let v := (x ^ 4 + y ^ 4).val;
    v = 0 ∨ v = 7 ∨ v = 8 ∨ v = 11 → x = 0 ∧ y = 0) a b h13
  rw [ZMod.natCast_eq_zero_iff] at ha hb
  exact (by decide : ¬13 ∣ 1) (hab.gcd_eq_one ▸ Nat.dvd_gcd ha hb)
