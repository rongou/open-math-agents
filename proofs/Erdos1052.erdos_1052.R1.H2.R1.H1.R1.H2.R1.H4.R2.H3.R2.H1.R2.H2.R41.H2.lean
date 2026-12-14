import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H1_R2_H2_R41
import Mathlib

/-!
An odd prime divisor of the successor of the smallest odd prime divisor would
give a smaller odd prime divisor of the unitary perfect number.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H1_R2_H2_R41.H2 := by
  intro n p hn hp hp₂ hmin hp_exp
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hsucc : p + 1 ∣ 2 * n := by
    have h := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    -- adapted from `prod_eq_two_mul` in reductions/Erdos1052.erdos_1052.R1.lean
    rwa [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, hp_exp, pow_one, Nat.add_comm 1 p] at h
  have heven : 2 ∣ p + 1 :=
    even_iff_two_dvd.mp (hp_prime.odd_of_ne_two hp₂).add_one
  refine ⟨(p + 1).primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p) ?_⟩
  intro q hq hq_dvd
  by_contra hq₂
  have hq_not_dvd_two : ¬ q ∣ 2 :=
    fun h => hq₂ ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have hqn : q ∣ n := (hq.dvd_mul.mp (hq_dvd.trans hsucc)).resolve_left hq_not_dvd_two
  have hpq : p ≤ q := hmin q (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩) hq₂
  obtain ⟨k, hk⟩ := heven
  have hqk : q ∣ k := (hq.dvd_mul.mp (hk ▸ hq_dvd)).resolve_left hq_not_dvd_two
  have hqle : q ≤ k := Nat.le_of_dvd (by omega) hqk
  have hpge := hp_prime.two_le
  omega
