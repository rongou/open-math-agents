import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H2_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R2

def H1 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_even := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
    let c_even := ∏ q ∈ R_even, q ^ n.factorization q
    4 ≤ S.card → 3 ∈ R_even → 4 ≤ n.factorization 2 →
    IsSquare c_even →
    (∏ q ∈ R_even, (1 + q ^ n.factorization q)).factorization 2 = R_even.card →
    Nat.Coprime 3 (∏ q ∈ R_even, (1 + q ^ n.factorization q)) →
    63 * (∏ q ∈ R_even, (1 + q ^ n.factorization q)) ≤ 80 * c_even →
    ∀ q ∈ R_even, ∀ p ∈ n.primeFactors,
      q ^ 2 ∣ 1 + p ^ n.factorization p → q ≤ P

def H2 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_even := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
    let c_even := ∏ q ∈ R_even, q ^ n.factorization q
    4 ≤ S.card → 3 ∈ R_even → 4 ≤ n.factorization 2 →
    IsSquare c_even →
    (∏ q ∈ R_even, (1 + q ^ n.factorization q)).factorization 2 = R_even.card →
    Nat.Coprime 3 (∏ q ∈ R_even, (1 + q ^ n.factorization q)) →
    63 * (∏ q ∈ R_even, (1 + q ^ n.factorization q)) ≤ 80 * c_even →
    ∀ q ∈ R_even, ∀ p ∈ n.primeFactors, ∀ r ∈ n.primeFactors,
      r ≠ p → q ∣ Nat.gcd (1 + p ^ n.factorization p) (1 + r ^ n.factorization r) → q ≤ P

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H2_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, fun n hn hs h3 ha hsq hv hc hr q hq => ?_⟩
  let f := fun p : ℕ => 1 + p ^ n.factorization p
  obtain ⟨hm, _, he, _⟩ := Finset.mem_filter.mp hq
  have prime := Nat.prime_of_mem_primeFactors hm
  obtain ⟨hpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hprod
  change (∏ p ∈ n.primeFactors, f p) = 2 * n at hprod
  have hd : q ^ 2 ∣ ∏ p ∈ n.primeFactors, f p := by
    rw [hprod]
    exact ((prime.pow_dvd_iff_le_factorization hpos.ne').mpr he).trans (dvd_mul_left n 2)
  have hdq := (dvd_pow_self q (by decide : 2 ≠ 0)).trans hd
  obtain ⟨p, hp, hqp⟩ := (prime.prime.dvd_finsetProd_iff _).mp hdq
  by_cases ht : q ∣ ∏ r ∈ n.primeFactors.erase p, f r
  · obtain ⟨r, hmem, hqr⟩ := (prime.prime.dvd_finsetProd_iff _).mp ht
    obtain ⟨hne, hrm⟩ := Finset.mem_erase.mp hmem
    exact (hB n hn hs h3 ha hsq hv hc hr q hq p hp r hrm hne
      (Nat.dvd_gcd hqp hqr)).trans (le_max_right A B)
  · rw [← Finset.mul_prod_erase n.primeFactors f hp] at hd
    have hsingle := ((prime.coprime_iff_not_dvd.mpr ht).pow_left 2).dvd_of_dvd_mul_right hd
    exact (hA n hn hs h3 ha hsq hv hc hr q hq p hp hsingle).trans (le_max_left A B)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H2_R2_H1_R1
