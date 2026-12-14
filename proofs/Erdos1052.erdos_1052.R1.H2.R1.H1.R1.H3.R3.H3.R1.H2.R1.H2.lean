import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R1_H2_R1

/-! Divisibility and valuation identities for the factors of a unitary perfect number. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3 (seed_dvd_two_mul prod_eq_two_mul_up)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R1_H2_R1.H2 := by
  intro n hn S _ _ _ _ ha _ hbudget _
  refine ⟨?_, ?_, ?_⟩
  · let t := 2 ^ padicValNat 2 n
    have ht : t ∣ n := pow_padicValNat_dvd
    have htwo : 2 ∣ t := dvd_pow_self 2 (by omega)
    have hc : (1 + t).Coprime t := Nat.coprime_add_self_left.mpr (by simp)
    have hseed : 1 + t ∣ 2 * n := by
      simpa only [t, Nat.add_comm 1] using seed_dvd_two_mul hn (by omega)
    have hd : 1 + t ∣ n := (hc.coprime_dvd_right htwo).dvd_mul_left.mp hseed
    apply hc.dvd_mul_right.mp
    change 1 + t ∣ n / t * t
    rw [Nat.div_mul_cancel ht]
    exact hd
  · simpa only [Nat.factorization_def _ Nat.prime_two] using hbudget
  · intro q hq r hr hr2 hrq
    have hqmem := Finset.mem_of_mem_erase hq
    have hprod : 1 + q ^ n.factorization q ∣ 2 * n := by
      rw [← prod_eq_two_mul_up hn]
      exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hqmem
    have hrn : r ∣ n := (hr.dvd_mul.mp (hrq.trans hprod)).resolve_left
      (fun h => hr2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hr.ne_one))
    refine ⟨Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩⟩, ?_⟩
    intro heq
    subst q
    have he := (hr.factorization_pos_of_dvd hn.2.ne' hrn).ne'
    exact hr.not_dvd_one ((Nat.dvd_add_iff_left (dvd_pow_self r he)).mpr hrq)
