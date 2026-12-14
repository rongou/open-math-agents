import OMAReductions.R_oeis_a284919_R1

-- Shorter proof of the finite step originally proved by @Whiteoak789.
-- All numbers tested are below 32², so trial division stops at 31.
private def smallPrime (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < 1024) &&
    (List.range 32).all fun d => decide (d < 2 ∨ n ≤ d) || n % d != 0

private theorem prime_of_test {n : ℕ} (h : smallPrime n = true) : n.Prime := by
  simp only [smallPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, bne_iff_ne] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1.1, fun d hd hs hdvd => ?_⟩
  have lt : d < 32 := hs.trans_lt (Nat.sqrt_lt.mpr h.1.2)
  have dn := hs.trans_lt (Nat.sqrt_lt_self h.1.1)
  exact (h.2 d lt).resolve_left (by omega) (Nat.mod_eq_zero_of_dvd hdvd)

-- Every multiple of six from 12 to 900 has a prime witness at most 67.
theorem OMA.solution : OMA.R_oeis_a284919_R1.H1 := by
  intro E hE hIn hpos h6
  rw [Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd]
  intro hd
  obtain ⟨⟨m, hm⟩, hno⟩ := hIn
  obtain ⟨k, rfl⟩ : 6 ∣ E := by omega
  -- Try the primes covering the most cases first.
  have witnesses : ∀ i < 151, 2 ≤ i →
      ∃ p ∈ ([5, 7, 41, 53, 11, 13, 31, 19, 43, 23, 61, 67] : List ℕ),
      p < 6 * i ∧ smallPrime p = true ∧ smallPrime (6 * i - p) = true ∧
        smallPrime (6 * i + p) = true := by
    decide +kernel
  obtain ⟨p, _, lt, hp, hm, ha⟩ := witnesses k (by omega) (by omega)
  exact hno ⟨p, prime_of_test hp, lt, prime_of_test hm, prime_of_test ha⟩
