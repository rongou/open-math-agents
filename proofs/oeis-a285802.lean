import OMAStatements.S_oeis_a285802

/-! Split off the full power of ten, then apply the earlier proof's two-digit residue test
to the remaining factor. Multiplication by the removed power appends only zero digits. -/

open Nat OMA.S_oeis_a285802

theorem OMA.solution : type_of% @OMA.S_oeis_a285802.main := by
  refine ⟨?_, ?_, by unfold HasSeven; decide⟩
  · intro n hn
    obtain ⟨e, m, hm, rfl⟩ := exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 10 (by decide)
    have key : ∀ r < 100, r % 10 ≠ 0 → ∃ k < 36, 0 < k ∧
        ((k * r) % 10 = 7 ∨ (k * r / 10) % 10 = 7) := by decide +kernel
    obtain ⟨k, hk, hk0, hr⟩ := key (m % 100) (by omega) (by omega)
    have hd : (k * m) % 10 = 7 ∨ (k * m / 10) % 10 = 7 := by
      have he : k * m % 100 = k * (m % 100) % 100 := by simp [Nat.mul_mod]
      omega
    have hp : 0 < k * m := by omega
    have h7 : HasSeven (k * m) := by
      unfold HasSeven
      rw [digits_def' (by decide) hp]
      rcases hd with hd | hd
      · simp [hd]
      · rw [digits_def' (by decide) (by omega)]
        simp [hd]
    refine ⟨k, hk0, by omega, ?_⟩
    unfold HasSeven at *
    rw [show k * (10^e * m) = 10^e * (k*m) by ac_rfl,
      digits_base_pow_mul (by decide) hp]
    exact List.mem_append_right _ h7
  · have d : ∀ k < 35, 1 ≤ k → ¬ HasSeven (k * 2) := by unfold HasSeven; decide +kernel
    exact fun k hk hlt => d k hlt hk
