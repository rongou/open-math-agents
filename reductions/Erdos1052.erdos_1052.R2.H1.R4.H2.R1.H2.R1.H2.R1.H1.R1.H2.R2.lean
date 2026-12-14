import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1

/-! Bound the prime support using the two-adic valuation of the unitary divisor sum. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2

open scoped BigOperators

-- Bound the two-adic exponent on the specified arithmetic branch.
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_odd := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
    let c_odd := ∏ q ∈ R_odd, q ^ n.factorization q
    4 ≤ S.card → 3 ∈ R_odd → 5 ≤ n.factorization 2 →
    (∏ q ∈ R_odd, (1 + q)) ∣ (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) →
    (∏ q ∈ R_odd, (1 + q ^ n.factorization q)).factorization 2 =
      ∑ q ∈ R_odd, (1 + q).factorization 2 →
    225 * (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) ≤ 238 * c_odd →
    n.factorization 2 ≤ K

-- Finiteness for a bounded number of prime-power components.
def H2 : Prop :=
  ∀ k : ℕ, ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ k → n ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  rintro ⟨K, hK⟩ hf b
  obtain ⟨M, hM⟩ := hf (K + 2)
  refine ⟨M, ?_⟩
  intro n hn S R c hs h3 h2 hd hv ha hex
  obtain ⟨q, hq, hbq⟩ := hex
  have he := hK n hn hs h3 h2 hd hv ha
  have hm := (Finset.mem_filter.mp hq).1
  have hn0 := (Nat.mem_primeFactors.mp hm).2.2
  have hprod := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn0).symm.trans
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
  let T := n.primeFactors.erase 2
  have oddTerm (p : ℕ) (hp : p ∈ T) : 2 ∣ 1 + p ^ n.factorization p := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
    have ho : Odd (p ^ n.factorization p) := ((Nat.mem_primeFactors.mp hmem).1.odd_of_ne_two hne).pow
    obtain ⟨a, ha⟩ := ho
    exact ⟨a+1, by omega⟩
  have hterms : (∏ p ∈ T, 2) ∣ ∏ p ∈ T, (1 + p ^ n.factorization p) :=
    Finset.prod_dvd_prod_of_dvd _ _ oddTerm
  have hsub : (∏ p ∈ T, (1 + p ^ n.factorization p)) ∣ 2*n := by
    rw [← hprod]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
  have hpow : 2 ^ T.card ∣ 2*n := by simpa using hterms.trans hsub
  have hcard := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity : 2*n ≠ 0)).mp hpow
  rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply] at hcard
  have htwo : (2 : ℕ).factorization 2 = 1 := by rw [Nat.prime_two.factorization]; simp
  rw [htwo] at hcard
  have hle : n.primeFactors.card ≤ K + 2 := by
    dsimp [T] at hcard
    by_cases h : 2 ∈ n.primeFactors
    · rw [Finset.card_erase_of_mem h] at hcard
      omega
    · rw [Finset.erase_eq_of_notMem h] at hcard
      omega
  exact ⟨q, hq, hbq, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0)
    (Nat.mem_primeFactors.mp hm).2.1).trans (hM n hn hle)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1_H2_R2
