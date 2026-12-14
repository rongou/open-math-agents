import OMAStatements.S_oeis_a377320

open OMA.S_oeis_a377320 in
theorem OMA.solution : type_of% @OMA.S_oeis_a377320.main := by
  intro goldbach n hn
  obtain ⟨p, q, hp, hq, hpq, hsum⟩ := goldbach (n + n) (by omega) ⟨n, rfl⟩
  have roots : (primeGaps n).Nonempty := by
    refine ⟨n - p, by omega, by have := hp.pos; omega, ?_, ?_⟩
    · rwa [(by omega : n - (n - p) = p)]
    · rwa [(by omega : n + (n - p) = q)]
  have inclusion : primeGaps n ⊆ equalFactorGaps n := by
    rintro k ⟨hk, hkn, left, right⟩
    exact ⟨hk, hkn, by simp_all [Nat.primeFactorsList_prime]⟩
  have gaps := roots.mono inclusion
  exact ⟨roots, gaps, (Nat.sInf_mem gaps).1, Nat.sInf_le (inclusion (Nat.sInf_mem roots))⟩

