import OMAReductions.R_GoldbachConjecture_goldbach_R1_H2_R1

-- Proof of GoldbachConjecture.goldbach.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
Proves `GoldbachConjecture.goldbach.R1.H2.R1.H1`: lifts the half-range mod-6 wheel and
bounded Eratosthenes `√`-sieve condition on `p, 2m - p` back to primality in `goldbach.R1.H2`.
-/

private lemma prime_of_coprime_six_sieve {k : ℕ} (hk : 2 ≤ k) (hcop : Nat.Coprime k 6)
    (hdiv : ∀ r : ℕ, r.Prime → 5 ≤ r → r ^ 2 ≤ k → ¬ r ∣ k) : k.Prime := by
  by_contra hnp
  let r : ℕ := k.minFac
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  have hrd : r ∣ k := Nat.minFac_dvd k
  have hrsq : r ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hnp
  have hr2 : 2 ≤ r := hrp.two_le
  have hr_ne2 : r ≠ 2 := by
    intro h
    have hg : 2 ∣ Nat.gcd k 6 := Nat.dvd_gcd (h ▸ hrd) (by decide)
    rw [hcop.gcd_eq_one] at hg
    exact absurd hg (by decide)
  have hr_ne3 : r ≠ 3 := by
    intro h
    have hg : 3 ∣ Nat.gcd k 6 := Nat.dvd_gcd (h ▸ hrd) (by decide)
    rw [hcop.gcd_eq_one] at hg
    exact absurd hg (by decide)
  have hr_ne4 : r ≠ 4 := fun h => absurd (h ▸ hrp) (by decide)
  exact hdiv r hrp (by omega) hrsq hrd

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R1_H2_R1.H1 := by
  intro hsieve n hn heven
  obtain ⟨m, rfl⟩ := heven
  have hm : 5001 ≤ m := by omega
  obtain ⟨p, hp3, hpm, hpcop, hqcop, hpsieve, hqsieve⟩ := hsieve m hm
  have hp_nat : p.Prime := by
    rcases hpcop with rfl | hc
    · decide
    · exact prime_of_coprime_six_sieve (by omega) hc hpsieve
  have hq_nat : (2 * m - p).Prime :=
    prime_of_coprime_six_sieve (by omega) hqcop hqsieve
  exact ⟨p, 2 * m - p, Nat.prime_iff.mp hp_nat, Nat.prime_iff.mp hq_nat, by omega⟩
