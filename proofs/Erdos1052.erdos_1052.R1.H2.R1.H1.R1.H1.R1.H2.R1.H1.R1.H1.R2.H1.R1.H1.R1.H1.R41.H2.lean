import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R41
import Mathlib

/-!
If the least odd prime factor `p` of a unitary perfect number occurs to the first power,
then `p + 1` is a power of two. The proof uses @adammcarter's unitary-divisor product
formula and the least-prime argument from @Hankyone's parallel proof of the lemma.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R41.H2 := by
  intro n p hn hp hp_ne_two hmin hfac
  have hp_add_one_dvd : p + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    simpa only [hfac, pow_one, Nat.add_comm] using
      Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
  refine ⟨(p + 1).primeFactorsList.length,
    Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p) ?_⟩
  intro q hq hq_dvd
  by_contra hq_ne_two
  have hq_dvd_n : q ∣ n :=
    (hq.dvd_mul.mp (hq_dvd.trans hp_add_one_dvd)).resolve_left fun h =>
      hq_ne_two ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have hp_le_q : p ≤ q :=
    hmin q (Nat.mem_primeFactors.mpr ⟨hq, hq_dvd_n, hn.2.ne'⟩) hq_ne_two
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have htwo_dvd : 2 ∣ p + 1 := by
    have hp_mod := hp_prime.eq_two_or_odd.resolve_left hp_ne_two
    omega
  have htwice_q_le : q * 2 ≤ p + 1 :=
    Nat.le_of_dvd (Nat.succ_pos p)
      (Nat.Prime.dvd_mul_of_dvd_ne hq_ne_two hq Nat.prime_two hq_dvd htwo_dvd)
  have hp_ge_two := hp_prime.two_le
  omega
