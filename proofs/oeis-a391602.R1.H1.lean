import OMAReductions.R_oeis_a391602_R1

-- Source: https://oeis.org/A391602

theorem OMA.solution : OMA.R_oeis_a391602_R1.H1 := by
  let s : Finset ℕ := {2, 3, 5, 7, 11, 13, 19, 23, 29, 31}
  have hprod :
      (80061344 : ℕ) * (80061344 + 1) =
        2 ^ 5 * 3 ^ 3 * 5 * 7 ^ 4 * 11 ^ 2 * 13 * 19 * 23 * 29 * 31 := by
    norm_num
  have hn : (80061344 : ℕ) * (80061344 + 1) ≠ 0 := by
    norm_num
  have h2 : Nat.Prime 2 := by decide
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have h7 : Nat.Prime 7 := by decide
  have h11 : Nat.Prime 11 := by decide
  have h13 : Nat.Prime 13 := by decide
  have h19 : Nat.Prime 19 := by decide
  have h23 : Nat.Prime 23 := by decide
  have h29 : Nat.Prime 29 := by decide
  have h31 : Nat.Prime 31 := by decide
  have prime_dvd {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) :
      p ∣ q ↔ p = q := by
    simp only [Nat.dvd_prime hq, hp.ne_one, false_or]
  have hf : ((80061344 : ℕ) * (80061344 + 1)).primeFactors = s := by
    ext p
    have hd (hp : Nat.Prime p) : p ∣ (80061344 : ℕ) * (80061344 + 1) ↔ p ∈ s := by
      rw [hprod]
      simp only [pow_succ, pow_zero, one_mul, hp.dvd_mul,
        prime_dvd hp h2, prime_dvd hp h3, prime_dvd hp h5, prime_dvd hp h7,
        prime_dvd hp h11, prime_dvd hp h13, prime_dvd hp h19, prime_dvd hp h23,
        prime_dvd hp h29, prime_dvd hp h31, s, Finset.mem_insert,
        Finset.mem_singleton] <;> tauto
    rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, h, _⟩
      exact (hd hp).mp h
    · intro h
      have hp : Nat.Prime p := by
        simp only [s, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          assumption
      exact ⟨hp, (hd hp).mpr h, hn⟩
  have hsup : s.sup id = 31 := by decide
  have hcard : s.card = 10 := by decide
  have hcount : Nat.primeCounting 31 = 11 := by decide
  unfold OMA.R_oeis_a391602_R1.H1 OMA.S_oeis_a391602.delta
  rw [hf, hsup, hcount, hcard] <;> decide
