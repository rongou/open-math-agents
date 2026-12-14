import OMAReductions.R_oeis_a394782_R1

-- Step proof (proverF2u for @YevhenDiachenko0): if P = d * k with d, k ≥ 1 then k + d ≤ d * k + 1.
theorem OMA.solution : OMA.R_oeis_a394782_R1.H1 := by
  intro n x hx
  obtain ⟨-, d, ⟨k, hk⟩, rfl⟩ := hx.1
  rcases Nat.eq_zero_or_pos d with h0 | hd
  · subst h0
    simp
  · have hPpos : 0 < primorial (OMA.S_oeis_a394782.pr n) := primorial_pos _
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h
      · rw [h0, Nat.mul_zero] at hk
        omega
      · exact h
    rw [hk, Nat.mul_div_cancel_left k hd]
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
    nlinarith [Nat.zero_le (d' * k')]
