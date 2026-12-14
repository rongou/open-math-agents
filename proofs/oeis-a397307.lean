import OMAStatements.S_oeis_a397307

namespace OMA.SolA397307

open OMA.S_oeis_a397307

theorem main' : ∀ n : ℕ, 1 ≤ n → a n = (primeRepresentations n).card := by
  intro n _
  unfold a exponents primeRepresentations
  apply Finset.card_bij (fun k _ => n - 2 ^ k)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    obtain ⟨hkn, hk1, hp⟩ := hk
    have h2 := hp.two_le
    generalize hm : 2 ^ k = m at h2 hp ⊢
    refine ⟨by omega, hp, k, hkn, hk1, ?_⟩
    rw [hm]
    omega
  · intro k1 hk1 k2 hk2 h
    simp only [Finset.mem_filter, Finset.mem_range] at hk1 hk2
    have a1 := hk1.2.2.two_le
    have a2 := hk2.2.2.two_le
    have : 2 ^ k1 = 2 ^ k2 := by
      generalize 2 ^ k1 = m1 at *
      generalize 2 ^ k2 = m2 at *
      omega
    exact Nat.pow_right_injective (le_refl 2) this
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨_, hpp, k, hk', hk1, hpk⟩ := hp
    have : n - 2 ^ k = p := by
      generalize 2 ^ k = m at *
      omega
    refine ⟨k, ?_, this⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hk', hk1, this ▸ hpp⟩

end OMA.SolA397307

theorem OMA.solution : type_of% @OMA.S_oeis_a397307.main := OMA.SolA397307.main'
