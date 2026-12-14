import OMAStatements.S_oeis_a259301

/-! A composite second summand has a prime factor below the smaller
of the two selected primes, by the square bound on the least factor. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a259301.main := by
  intro a b k ha hb _ _ hab hk he hk'
  have := ha.two_le
  have bound : a + b < a * a := by
    nlinarith [Nat.mul_le_mul_right a (show 2 * k + 3 ≤ a by omega)]
  refine ⟨{a, b}, ?_, fun x y hx hy hsum => ?_⟩
  · intro p hp
    simp at hp
    rcases hp with rfl | rfl <;> exact ⟨by assumption, by omega⟩
  by_cases hy1 : y = 1
  · exact Or.inl ⟨a, by simp, 2*k+1, by linarith⟩
  by_cases hya : y = a
  · exact Or.inl ⟨b, by simp, 1, by omega⟩
  by_cases hyb : y = b
  · exact Or.inl ⟨a, by simp, 1, by omega⟩
  have hd := Nat.minFac_dvd y
  refine Or.inr ⟨y.minFac, Nat.minFac_prime hy1, ?_, ?_, hd⟩
  · have := Nat.le_of_dvd (by omega) hd
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases hp : y.Prime
  · simpa [hp.minFac_eq] using not_or.mpr ⟨hya, hyb⟩
  · have hs := Nat.minFac_sq_le_self (by omega) hp
    exact not_or.mpr ⟨by rintro rfl; nlinarith, by rintro rfl; nlinarith⟩
