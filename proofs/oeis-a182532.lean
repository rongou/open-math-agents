import OMAStatements.S_oeis_a182532

theorem OMA.solution : type_of% @OMA.S_oeis_a182532.main := by
  rintro C ⟨hC, -, hf⟩ h7 h17
  have : NeZero C := ⟨by omega⟩
  have L : ∀ p d g : ℕ, p ∣ C → g.Coprime p → 0 < d → (g : ZMod p) ^ d = 1 →
      (∀ r < d, (g : ZMod p) ^ r = 1 → r = 0) → d ∣ C - 1 := by
    intro p d g hp hg hd h1 hs
    obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hp (ZMod.unitOfCoprime g hg)
    have hk := (hf _ (ZMod.val_coe_unit_coprime u)).of_dvd hp
    rw [← ZMod.natCast_eq_natCast_iff] at hk
    have := congrArg ((↑) : (ZMod p)ˣ → ZMod p) hu
    push_cast at hk
    simp [ZMod.unitsMap] at this
    rw [ZMod.natCast_val, this, ← Nat.div_add_mod (C - 1) d, pow_add, pow_mul, h1, one_pow, one_mul] at hk
    exact Nat.dvd_of_mod_eq_zero (hs _ (Nat.mod_lt _ hd) hk)
  have : 48 ∣ C - 1 := Nat.lcm_dvd (L 7 6 3 h7 (by decide) (by decide) (by decide) (by decide))
    (L 17 16 3 h17 (by decide) (by decide) (by decide) (by decide))
  obtain ⟨m, rfl⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 7 17) h7 h17
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> exact ⟨m / 120, by omega⟩
