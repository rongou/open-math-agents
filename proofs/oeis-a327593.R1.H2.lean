import OMAReductions.R_oeis_a327593_R1

theorem OMA.solution : OMA.R_oeis_a327593_R1.H2 := by
  unfold OMA.R_oeis_a327593_R1.H2
  intro k hk h
  by_contra hne
  rw [Nat.not_even_iff_odd] at hne
  obtain ⟨r, rfl⟩ := hne
  have hd : 4 ∣ (2 * r + 1 + 1) ^ 2 := ⟨(r + 1) ^ 2, by ring⟩
  have h4 : 2 ^ (2 * r + 1) ≡ 1 [MOD 4] := Nat.ModEq.of_dvd hd h
  unfold Nat.ModEq at h4
  cases r with
  | zero => norm_num at h4
  | succ s =>
    have e : 2 ^ (2 * (s + 1) + 1) = 4 * 2 ^ (2 * s + 1) := by
      rw [show 2 * (s + 1) + 1 = (2 * s + 1) + 2 by ring, pow_add]; ring
    rw [e, Nat.mul_mod_right] at h4
    omega
