import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H2_R2_H1_R1

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → 2 ≤ R.card → 5 ≤ n.factorization 2 →
    ∀ p ∈ S, ∀ q : ℕ, q.Prime → q ^ 2 ∣ p + 1 → q ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → 2 ≤ R.card → 5 ≤ n.factorization 2 →
    ∀ p ∈ S, ∀ q : ℕ, q.Prime → q ∣ p + 1 →
      ∀ r ∈ n.primeFactors, r ≠ p → q ∣ 1 + r ^ n.factorization r → q ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H2_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn S R c hS hR ha p hp q hq hc ho
  have hd := ho.trans (Nat.ordCompl_dvd (p + 1) 2)
  by_cases hs : q ^ 2 ∣ p + 1
  · exact (hA n hn hS hR ha p hp q hq hs).trans (le_max_left _ _)
  have hRsub : R ⊆ n.primeFactors := Finset.filter_subset _ _
  have hqc : q ∈ c.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq, hc, OMA.R_Erdos1052_erdos_1052_R2.ppart_ne_zero hRsub⟩
  change q ∈ (∏ r ∈ R, r ^ n.factorization r).primeFactors at hqc
  rw [OMA.R_Erdos1052_erdos_1052_R2.primeFactors_ppart hRsub] at hqc
  have hmem := Finset.mem_filter.mp hqc
  have hnz := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have hpos := Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hmem.1)
  have he : n.factorization q ≠ 1 := hmem.2.2
  have hsq : q ^ 2 ∣ n := (hq.pow_dvd_iff_le_factorization hnz).mpr (by omega)
  let f := fun r => 1 + r ^ n.factorization r
  have hpm := Finset.mem_filter.mp hp
  have hprod : (p + 1) * (∏ r ∈ n.primeFactors.erase p, f r) = 2 * n := by
    have hfp : f p = p + 1 := by simp [f, hpm.2.2, Nat.add_comm]
    rw [← hfp, Finset.mul_prod_erase _ _ hpm.1,
      ← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnz]
    exact (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
  obtain ⟨t, ht⟩ := hd
  have hdiv := hsq.trans (dvd_mul_left n 2)
  rw [← hprod, ht, pow_two, mul_assoc, Nat.mul_dvd_mul_iff_left hq.pos] at hdiv
  rcases hq.dvd_mul.mp hdiv with h | h
  · exact False.elim (hs (by rw [ht, pow_two]; exact Nat.mul_dvd_mul_left q h))
  · obtain ⟨r, hr, hqr⟩ := (hq.prime.dvd_finsetProd_iff _).mp h
    exact (hB n hn hS hR ha p hp q hq ⟨t, ht⟩ r (Finset.mem_erase.mp hr).2
      (Finset.mem_erase.mp hr).1 hqr).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H2_R2_H1_R1
