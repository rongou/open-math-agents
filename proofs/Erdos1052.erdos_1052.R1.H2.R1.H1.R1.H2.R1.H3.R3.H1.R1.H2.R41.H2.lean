import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R41
import Mathlib

/-! The smallest odd prime factor of a unitary perfect number is Mersenne if it occurs to exponent one. -/

-- adapted from `two_pow_of_min` in Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H2.R41.H2.lean
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R3_H1_R1_H2_R41.H2 := by
  intro n p hn hp hp2 hmin hfac
  have hpPrime := Nat.prime_of_mem_primeFactors hp
  have hpGe := hpPrime.two_le
  have hpDvd : p + 1 ∣ 2 * n := by
    -- adapted from `prod_eq_two_mul` in Erdos1052.erdos_1052.R1.lean
    have h := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, hfac, pow_one, add_comm 1 p] at h
    exact h
  have hEven : Even (p + 1) := by
    obtain ⟨k, hk⟩ := hpPrime.odd_of_ne_two hp2
    exact ⟨k + 1, by omega⟩
  refine ⟨(p + 1).primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro r hr hrDvd
  by_contra hr2
  have hCoprime := (Nat.coprime_primes hr Nat.prime_two).mpr hr2
  have hrn : r ∣ n := hCoprime.dvd_of_dvd_mul_left (hrDvd.trans hpDvd)
  have hpLe : p ≤ r := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩) hr2
  -- An odd prime divisor of p + 1 already divides its half.
  obtain ⟨k, hk⟩ := hEven
  have heq : p + 1 = 2 * k := by omega
  have hrk : r ∣ k := hCoprime.dvd_of_dvd_mul_left (heq ▸ hrDvd)
  have hrLe := Nat.le_of_dvd (show 0 < k by omega) hrk
  omega
