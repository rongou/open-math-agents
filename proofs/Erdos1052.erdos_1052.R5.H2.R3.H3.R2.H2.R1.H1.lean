import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R5 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R2_H2_R1.H1 := by
  intro m q e hm hq hc he hprod
  have hm0 : m ≠ 0 := hm.ne'
  have hqe0 : q ^ e ≠ 0 := pow_ne_zero _ hq.ne_zero
  have hn0 : m * q ^ e ≠ 0 := mul_ne_zero hm0 hqe0
  have hcop : m.Coprime (q ^ e) := Nat.Coprime.pow_right _ hc
  have hpf : (m * q ^ e).primeFactors = m.primeFactors ∪ {q} := by
    rw [Nat.Coprime.primeFactors_mul hcop, Nat.primeFactors_prime_pow he.ne' hq]
  have hqm : q ∉ m.primeFactors := by
    intro h
    have h1 := Nat.dvd_of_mem_primeFactors h
    have h2 := Nat.dvd_gcd h1 (dvd_refl q)
    rw [hc.gcd_eq_one] at h2
    exact hq.not_dvd_one h2
  have hfac : (m * q ^ e).factorization = m.factorization + Finsupp.single q e := by
    rw [Nat.factorization_mul hm0 hqe0, hq.factorization_pow]
  have hdisj : Disjoint m.primeFactors {q} := Finset.disjoint_singleton_right.mpr hqm
  have heq : ∏ p ∈ (m * q ^ e).primeFactors, (1 + p ^ (m * q ^ e).factorization p) =
      (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) * (1 + q ^ e) := by
    rw [hpf, Finset.prod_union hdisj, Finset.prod_singleton]
    congr 1
    · apply Finset.prod_congr rfl
      intro p hp
      have hpq : p ≠ q := fun h => hqm (h ▸ hp)
      rw [hfac, Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hpq), add_zero]
    · rw [hfac, Finsupp.add_apply, Finsupp.single_apply, if_pos rfl,
        Nat.factorization_eq_zero_of_not_dvd, zero_add]
      intro h
      exact hqm (Nat.mem_primeFactors.mpr ⟨hq, h, hm0⟩)
  have h1 := sum_udiv_eq_prod hn0
  have h2 := sum_udiv_eq_sum_proper_add hn0
  refine ⟨?_, Nat.pos_of_ne_zero hn0⟩
  omega
