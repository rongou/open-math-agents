import OMAReductions.R_mo_461219_R2
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Source: reductions/mo-461219.R2.lean
/-! Separate the prime-power contribution to the two neighboring divisor sums. -/

namespace OMA.R_mo_461219_R2_H1_R1

open ArithmeticFunction

private theorem split_sigma (m : ℕ) (hm : 1 ≤ m) :
    (∑ d ∈ (4 * m ^ 2 - 1).divisors, d) =
      sigma 1 (2 * m - 1) * sigma 1 (2 * m + 1) := by
  have fac : 4 * m ^ 2 - 1 = (2 * m - 1) * (2 * m + 1) := by
    have h2 : 1 ≤ 2 * m := by omega
    have h4 : 1 ≤ 4 * m ^ 2 := by nlinarith only [hm, Nat.le_mul_self m]
    zify [h2, h4]
    ring
  have cop : (2 * m - 1).Coprime (2 * m + 1) := by
    have eq : 2 * m + 1 = 2 * m - 1 + 2 := by omega
    rw [eq, Nat.coprime_self_add_right]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  rw [← sigma_one_apply, fac]
  exact isMultiplicative_sigma.map_mul_of_coprime cop

private theorem power_budget {q r l u : ℕ} (hq : q.Prime)
    (hl : 0 < l) (hu : 0 < u) (divides : q ^ r ∣ sigma 1 l * sigma 1 u) :
    r ≤ (sigma 1 l).factorization q + (sigma 1 u).factorization q := by
  have hl0 : sigma 1 l ≠ 0 := (sigma_pos_iff.mpr hl).ne'
  have hu0 : sigma 1 u ≠ 0 := (sigma_pos_iff.mpr hu).ne'
  have hpow := (hq.pow_dvd_iff_le_factorization (mul_ne_zero hl0 hu0)).mp divides
  simpa only [Nat.factorization_mul hl0 hu0, Finsupp.add_apply] using hpow

/-- An odd prime power input, with the prime exponents allocated to the two divisor sums. -/
def H1 : Prop :=
  ∀ q k : ℕ, q.Prime → q ≠ 2 → 2 ≤ k →
    let l := sigma 1 (2 * q ^ k - 1)
    let u := sigma 1 (2 * q ^ k + 1)
    2 * k - 1 ≤ l.factorization q + u.factorization q →
    q - 1 ∣ l * u → (2 * q ^ k - 1).Prime

/-- A power of two input, with the total exponent of two in its neighboring divisor sums. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    2 * k ≤ (sigma 1 (2 ^ (k + 1) - 1)).factorization 2 +
      (sigma 1 (2 ^ (k + 1) + 1)).factorization 2 →
    (2 ^ (k + 1) - 1).Prime

theorem main : H1 → H2 → OMA.R_mo_461219_R2.H1 := by
  intro odd two q k hq hk hd
  have hn : 1 ≤ q ^ k := Nat.one_le_pow _ _ hq.pos
  rw [split_sigma _ hn] at hd
  by_cases he : q = 2
  · subst q
    have next : 2 * 2 ^ k = 2 ^ (k + 1) := (pow_succ' 2 k).symm
    have whole : 2 * (2 ^ k) ^ 2 = 2 ^ (2 * k + 1) := by
      rw [← pow_mul, mul_comm k 2, pow_succ']
    have phi : Nat.totient (2 * (2 ^ k) ^ 2) = 2 ^ (2 * k) := by
      simp only [whole, Nat.totient_prime_pow_succ Nat.prime_two,
        show (2 : ℕ) - 1 = 1 from rfl, mul_one]
    rw [phi] at hd
    have budget := power_budget Nat.prime_two (by omega : 0 < 2 * 2 ^ k - 1)
      (by omega : 0 < 2 * 2 ^ k + 1) hd
    rw [next] at budget ⊢
    exact two k hk budget
  · have cop : Nat.Coprime 2 ((q ^ k) ^ 2) :=
      (((Nat.coprime_primes Nat.prime_two hq).mpr (fun eq => he eq.symm)).pow_right k).pow_right 2
    have phi : Nat.totient (2 * (q ^ k) ^ 2) = q ^ (2 * k - 1) * (q - 1) := by
      rw [Nat.totient_mul cop, Nat.totient_two, one_mul, ← pow_mul, mul_comm k 2]
      exact Nat.totient_prime_pow hq (by omega)
    rw [phi] at hd
    have qpow := (dvd_mul_right (q ^ (2 * k - 1)) (q - 1)).trans hd
    have other := (dvd_mul_left (q - 1) (q ^ (2 * k - 1))).trans hd
    exact odd q k hq he hk
      (power_budget hq (by omega : 0 < 2 * q ^ k - 1) (by omega : 0 < 2 * q ^ k + 1) qpow)
      other

end OMA.R_mo_461219_R2_H1_R1
