import OMAStatements.S_oeis_a076135

open OMA.S_oeis_a076135

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a076135.main) := by
  intro h
  have hOne : (1 : ℕ) ∈ {n : ℕ | 0 < n ∧ O n + 1 = E n} := by
    simp [O, E, Finset.Icc_self, Finset.filter_singleton, Nat.primeFactorsList_one]
  have hle : (906180359 : ℕ) ≤ 1 := h.2 hOne
  exact (by decide : ¬ (906180359 : ℕ) ≤ 1) hle
