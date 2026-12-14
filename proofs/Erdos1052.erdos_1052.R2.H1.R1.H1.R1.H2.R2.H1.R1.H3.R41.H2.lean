import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R41
import Mathlib

/-! An odd prime dividing `p + 1` divides both `n` and `(p + 1) / 2`,
contradicting the minimality of `p`. -/

open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R41.H2 := by
  intro n p hn hp hp₂ hmin hfac
  have hpPrime := (Nat.mem_primeFactors.mp hp).1
  obtain ⟨hnPos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnPos.ne'] at hsum
  have hpDvd : p + 1 ∣ 2 * n := by
    have h := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    simpa only [hsum, hfac, pow_one, Nat.add_comm 1 p] using h
  obtain ⟨m, hm⟩ : 2 ∣ p + 1 := by
    have hodd := hpPrime.eq_two_or_odd.resolve_left hp₂
    omega
  refine ⟨(p + 1).primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
  intro r hr hrDvd
  by_contra hr₂
  have hrNotDvdTwo : ¬ r ∣ 2 := by
    simpa only [Nat.prime_dvd_prime_iff_eq hr Nat.prime_two] using hr₂
  have hrDvdN := (hr.dvd_mul.mp (hrDvd.trans hpDvd)).resolve_left hrNotDvdTwo
  have hpLeR := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrDvdN, hnPos.ne'⟩) hr₂
  have hrDvdM : r ∣ m := by
    rw [hm] at hrDvd
    exact (hr.dvd_mul.mp hrDvd).resolve_left hrNotDvdTwo
  have hrLeM := Nat.le_of_dvd (by omega : 0 < m) hrDvdM
  have hpGeTwo := hpPrime.two_le
  omega
