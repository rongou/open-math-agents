import OMAStatements.S_oeis_a338777

-- The maximum m of GB(2n) is prime, and 2n - m is too: otherwise its least prime factor is at most
-- sqrt(2n) and divides m(m - 2n), which GB excludes. Goldbach follows (4 = 2 + 2).
open OMA.S_oeis_a338777 in
theorem OMA.solution : type_of% @OMA.S_oeis_a338777.main := by
  refine (and_iff_left_of_imp ?d).2 ?_
  case d =>
    rintro P hall m hm ⟨k, hk⟩
    by_cases h4 : m = 4
    · exact ⟨2, 2, Nat.prime_two, Nat.prime_two, by omega⟩
    obtain ⟨x, _, _, hx, hy, _⟩ := P k (by omega) (hall k (by omega))
    exact ⟨2 * k - x, x, hx, hy, by omega⟩
  · intro n hn ha
    have hne : (GB (2 * n)).Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => ha (by simp [a, h])
    refine ⟨_, Finset.max'_mem _ hne, fun p => Finset.le_max' _ p, ?_⟩
    have hm := Finset.max'_mem _ hne
    generalize (GB (2 * n)).max' hne = m at hm ⊢
    simp only [GB, Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨_, _⟩, hp, hq⟩ := hm
    refine ⟨by_contra fun hr => hq (2 * n - m).minFac (Finset.mem_range.2 ?_) (Nat.minFac_prime (by omega)) ?_, hp, by omega⟩
    · have := Nat.le_sqrt'.2 ((Nat.minFac_sq_le_self (by omega : 0 < 2 * n - m) hr).trans (by omega : 2 * n - m ≤ 2 * n))
      omega
    · rw [show (m : ℤ) - ((2 * n : ℕ) : ℤ) = -((2 * n - m : ℕ) : ℤ) by omega]
      exact ((Int.natCast_dvd_natCast.2 (Nat.minFac_dvd _)).neg_right).mul_left _
