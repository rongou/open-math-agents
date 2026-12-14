import OMAStatements.S_oeis_a348320

/-!
# Reduction of OEIS A348320 (Simmons conjecture) to prime exponents and the exponents 6, 8, 9

The target is Simmons's conjecture `∀ n k, 1 < n → 5 ≤ k → ¬ IsPal (n ^ k)` together with its
consequence that `m ^ k` is a term of A348320 for every palindrome `m > 1` and `k ≥ 5`.

The consequence is discharged here: `m ^ k` is a perfect power of the palindrome `m`, and it is not
a palindrome by Simmons's conjecture.

Simmons's conjecture is reduced to finitely many exponent shapes. If `d ∣ k` with `k = d * j`, then
`n ^ k = (n ^ j) ^ d` and `n ^ j > 1`, so it is enough to rule out palindromes `m ^ d` for one
divisor `d` of `k`. Write `k = 2^a * 3^b * r` with `r` coprime to `6`. If `r > 1`, its least prime
factor is a prime `q ≥ 5` dividing `k` (`H1`). Otherwise `k = 2^a * 3^b ≥ 5`, which forces
`8 ∣ k` (`a ≥ 3`), `9 ∣ k` (`b ≥ 2`) or `6 ∣ k` (`a, b ≥ 1`); the remaining shapes are
`1, 2, 3, 4`. So the conjecture follows from: no palindromic `n ^ q` for primes `q ≥ 5` (`H1`), and
no palindromic sixth (`H2`), eighth (`H3`) or ninth (`H4`) powers of `n > 1`.
-/

namespace OMA.R_oeis_a348320_R2

open OMA.S_oeis_a348320

/-- Simmons's conjecture for prime exponents: no `n ^ q` with `n > 1` and `q ≥ 5` prime is a
decimal palindrome. -/
def H1 : Prop := ∀ n q : ℕ, 1 < n → q.Prime → 5 ≤ q → ¬ IsPal (n ^ q)

/-- No sixth power `n ^ 6` with `n > 1` is a decimal palindrome. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → ¬ IsPal (n ^ 6)

/-- No eighth power `n ^ 8` with `n > 1` is a decimal palindrome. -/
def H3 : Prop := ∀ n : ℕ, 1 < n → ¬ IsPal (n ^ 8)

/-- No ninth power `n ^ 9` with `n > 1` is a decimal palindrome. -/
def H4 : Prop := ∀ n : ℕ, 1 < n → ¬ IsPal (n ^ 9)

/-- Simmons's conjecture from the four exponent cases. -/
theorem simmons_of (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
    ∀ n k : ℕ, 1 < n → 5 ≤ k → ¬ IsPal (n ^ k) := by
  intro n k hn hk
  have key : ∀ d, d ∣ k → (∀ m, 1 < m → ¬ IsPal (m ^ d)) → ¬ IsPal (n ^ k) := by
    intro d ⟨j, hj⟩ hd
    have hj0 : j ≠ 0 := by rintro rfl; omega
    have hnk : n ^ k = (n ^ j) ^ d := by rw [hj, ← pow_mul, mul_comm]
    rw [hnk]
    exact hd _ (Nat.one_lt_pow hj0 hn)
  obtain ⟨a, k1, h2k1, hk1e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : k ≠ 0) 2 (by norm_num)
  have hk1 : k1 ≠ 0 := by rintro rfl; simp at hk1e; omega
  obtain ⟨b, k2, h3k2, hk2e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk1 3 (by norm_num)
  subst hk1e hk2e
  by_cases hk2 : k2 = 1
  · subst hk2
    by_cases ha : 3 ≤ a
    · apply key 8 _ h3
      have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
      rw [h8]; exact Dvd.dvd.mul_right (pow_dvd_pow 2 ha) _
    by_cases hb : 2 ≤ b
    · apply key 9 _ h4
      have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
      rw [h9]; exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow 3 hb) _) _
    by_cases hab : 1 ≤ a ∧ 1 ≤ b
    · apply key 6 _ h2
      have h6 : (6 : ℕ) = 2 * 3 := by norm_num
      rw [h6]
      exact mul_dvd_mul (dvd_pow_self 2 (by omega)) (Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) 1)
    · exfalso
      interval_cases a <;> interval_cases b <;> simp_all
  · have hq := Nat.minFac_prime hk2
    have hqd : k2.minFac ∣ k2 := Nat.minFac_dvd k2
    have hq2 : k2.minFac ≠ 2 := by
      intro h; apply h2k1; rw [← h]; exact Dvd.dvd.mul_left hqd _
    have hq3 : k2.minFac ≠ 3 := by
      intro h; apply h3k2; rw [← h]; exact hqd
    have hq4 : k2.minFac ≠ 4 := by
      intro h; rw [h] at hq; norm_num at hq
    have hq5 : 5 ≤ k2.minFac := by have := hq.two_le; omega
    exact key _ (Dvd.dvd.mul_left (Dvd.dvd.mul_left hqd _) _) (fun m hm => h1 m _ hm hq hq5)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a348320.main := by
  intro h1 h2 h3 h4
  have hs := simmons_of h1 h2 h3 h4
  exact ⟨hs, fun m k hm hpal hk => ⟨⟨m, k, hpal, by omega, rfl⟩, hs m k hm hk⟩⟩

end OMA.R_oeis_a348320_R2
