import OMAStatements.S_oeis_a394621

open OMA.S_oeis_a394621 in
theorem OMA.solution : type_of% @OMA.S_oeis_a394621.main := by
  have hodd : ∀ k, IsTerm k → Odd k → (k - 2).Prime ∧ ∃ a b : ℕ, k = a ^ 2 + b ^ 2 + 4 := by
    rintro k ⟨p, q, hp, hq, hs, x, y, h⟩ ⟨j, hj⟩
    obtain rfl : p = 2 := by
      rcases hp.eq_two_or_odd with h1 | h1
      · exact h1
      have h3 := hp.two_le
      rcases hq.eq_two_or_odd with rfl | h2
      · have : (3 : ℤ) ≤ p := by omega
        push_cast [hs] at h
        nlinarith [sq_nonneg x, sq_nonneg y]
      · omega
    refine ⟨by rwa [(by omega : k - 2 = q)], x.natAbs, y.natAbs, ?_⟩
    zify
    simp only [sq_abs]
    push_cast at h
    linarith
  refine ⟨fun k hk ho => ?_, fun k hk ho => ?_, fun k ⟨p, q, hp, hq, hs, _⟩ ⟨j, hj⟩ => ?_⟩
  · obtain ⟨h, a, b, e⟩ := hodd k hk ho
    exact ⟨h, a, b, by omega⟩
  · obtain ⟨-, a, b, e⟩ := hodd k hk ho
    exact ⟨a, b, by omega⟩
  · have := hp.two_le
    have := hq.two_le
    obtain ⟨m, hm | hm⟩ : ∃ m, k = 4 * m + 4 ∨ k = 4 * m + 6 := ⟨(k - 4) / 4, by omega⟩
    · refine ⟨4 * m + 2, ?_⟩
      have : Nat.gcd (4 * m + 2) 4 = 2 := by
        rw [Nat.gcd_comm, Nat.gcd_rec, (by omega : (4 * m + 2) % 4 = 2)]; rfl
      simp only [A145979, this]
      omega
    · refine ⟨2 * m + 1, ?_⟩
      have : Nat.gcd (2 * m + 1) 4 = 1 := by
        rw [Nat.gcd_comm, Nat.gcd_rec]
        rcases (by omega : (2 * m + 1) % 4 = 1 ∨ (2 * m + 1) % 4 = 3) with h | h <;> simp [h]
      simp only [A145979, this, Nat.div_one]
      omega

