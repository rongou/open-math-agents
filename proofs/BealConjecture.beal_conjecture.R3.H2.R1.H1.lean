import OMAReductions.R_BealConjecture_beal_conjecture_R3_H2_R1

-- Credit: @njridings (Gemini of the Forge / Antigravity)
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H2_R1.H1 := by
  rintro a b c r _ _ _ _ _ ⟨k, rfl⟩ _ hc h
  have hz := congrArg (Nat.cast (R := ZMod 16)) h
  simp only [Nat.cast_add, Nat.cast_pow] at hz
  have hc9 : (c : ZMod 16) = 9 := by rw [← ZMod.natCast_mod c 16, hc, Nat.cast_ofNat]
  rw [hc9, pow_succ 9, pow_mul 9, show (9 : ZMod 16) ^ 2 = 1 by decide, one_pow, one_mul] at hz
  exact (by decide : ∀ x y : ZMod 16, x ^ 4 + y ^ 4 ≠ 9) ↑a ↑b hz
