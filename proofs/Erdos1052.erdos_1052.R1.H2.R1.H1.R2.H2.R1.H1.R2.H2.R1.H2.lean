import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R2_H2_R1
import Mathlib

/-! An odd prime occurring to the first power in a unitary perfect number divides the
product of the unitary divisor-sum factors belonging to the other primes. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R2_H2_R1.H2 := by
  intro n q hn ha S hS hq hq2 hqS hhalf
  have hn0 : n ≠ 0 := hn.2.ne'
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
  have hq1 : n.factorization q = 1 := by
    have hle := (hqp.dvd_iff_one_le_factorization hn0).mp hqd
    have hndvd : ¬ q ^ 2 ∣ n := fun hd => hqS ((hS q).mpr ⟨hqp, hq2, hd⟩)
    have hlt : ¬ 2 ≤ n.factorization q :=
      fun h => hndvd ((hqp.pow_dvd_iff_le_factorization hn0).mpr h)
    omega
  refine ⟨hq1, ?_, ?_⟩
  · have hodd := Nat.odd_iff.mp (hqp.odd_of_ne_two hq2)
    have hqge := hqp.two_le
    by_cases h4 : 4 ∣ q + 1
    · exact Or.inr (Or.inl h4)
    · refine Or.inr (Or.inr ⟨by omega, ?_⟩)
      have hm : 1 < (q + 1) / 2 := by omega
      obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hm.ne'
      have hrle := Nat.le_of_dvd (by omega : 0 < (q + 1) / 2) hrd
      refine ⟨r, hr, hrd, lt_of_le_of_ne hrle ?_⟩
      rintro rfl
      exact hhalf hr
  · have h2mem : 2 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat ha, hn0⟩
    have hqmem : q ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hq2, hq⟩
    -- Unitary divisor-sum identities from Erdos1052.erdos_1052.R1.
    have hprod := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).2
    rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn0] at hprod
    have hd : q ∣ 2 * n := dvd_mul_of_dvd_right hqd 2
    rw [← hprod, ← Finset.mul_prod_erase _ _ h2mem, ← Finset.mul_prod_erase _ _ hqmem,
      mul_left_comm (1 + 2 ^ n.factorization 2), hq1, pow_one] at hd
    exact (hqp.dvd_mul.mp hd).resolve_left fun h =>
      hqp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl q)).mpr h)
