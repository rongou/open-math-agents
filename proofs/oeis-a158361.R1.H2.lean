import OMAReductions.R_oeis_a158361_R1

-- Step oeis-a158361.R1.H2: hypothesis H2 of reduction oeis-a158361.R1
-- Credit: @markgoho
-- H2 := ∀ q : ℕ, q.Prime → ∃ n : ℕ, (¬ (q : ℤ) ∣ (n : ℤ)) ∧ (¬ (q : ℤ) ∣ (n : ℤ) ^ 4 + 16)
--
-- Method: n = 1 gives the value 17, which only the prime 17 divides; for q = 17 take n = 2,
-- where the value is 32.

theorem OMA.solution : OMA.R_oeis_a158361_R1.H2 := by
  intro q hq
  by_cases h17 : q = 17
  · subst h17
    exact ⟨2, by norm_num, by norm_num⟩
  · refine ⟨1, ?_, ?_⟩
    · intro h
      have h1 : q ∣ 1 := by exact_mod_cast h
      exact hq.one_lt.ne' (Nat.dvd_one.mp h1)
    · intro h
      have h1 : q ∣ 17 := by exact_mod_cast h
      exact h17 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h1)
