import OMAStatements.S_oeis_a010051

-- Credit: @astrosumit-051 (accepted proof #224524) and @grivera82 (recurrence in #156770).
-- Combine both harmonic residues into one cast calculation using the recurrence.
open OMA.S_oeis_a010051 Finset Nat

theorem OMA.solution : type_of% @OMA.S_oeis_a010051.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hs (j : ℕ) : H (j + 1) = (j + 1) * H j + j ! := by
    unfold H
    rw [Finset.sum_Icc_succ_top (by omega), Nat.factorial_succ,
      Nat.mul_div_cancel_left _ (Nat.succ_pos j), Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact Nat.mul_div_assoc _ (Nat.dvd_factorial hk.1 hk.2)
  have key : H (m + 1) * H (m + 1 + 1) % (m + 1) = m ! * m ! % (m + 1) := by
    change H (m + 1) * H (m + 1 + 1) ≡ m ! * m ! [MOD m + 1]
    rw [← ZMod.natCast_eq_natCast_iff, hs (m + 1), hs m, Nat.factorial_succ m]
    push_cast
    have hz : (m : ZMod (m + 1)) + 1 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_one] using ZMod.natCast_self (m + 1)
    rw [hz] <;> ring
  rw [key]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [a, Nat.not_prime_one]
  by_cases hp : (m + 1).Prime
  · have : Fact (m + 1).Prime := ⟨hp⟩
    have hw : ((m ! : ℕ) : ZMod (m + 1)) = -1 := by
      simpa using ZMod.wilsons_lemma (p := m + 1)
    have h : m ! * m ! ≡ 1 [MOD m + 1] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      rw [hw]
      ring
    have h2 : m ! * m ! % (m + 1) = 1 % (m + 1) := h
    rw [h2, Nat.mod_eq_of_lt (by omega)]
    simp [a, hp]
  · obtain ⟨d, ⟨e, he⟩, hd2, hdlt⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
    have he1 : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with rfl | h
      · simp at he
      · exact h
    have hele : e ≤ m := by
      by_contra! h
      have := Nat.mul_le_mul hd2 (show m + 1 ≤ e by omega)
      omega
    have hdvd : (m + 1) ∣ m ! * m ! := by
      rw [he]
      exact Nat.mul_dvd_mul (Nat.dvd_factorial (by omega) (by omega))
        (Nat.dvd_factorial he1 hele)
    rw [Nat.mod_eq_zero_of_dvd hdvd]
    simp [a, hp]
