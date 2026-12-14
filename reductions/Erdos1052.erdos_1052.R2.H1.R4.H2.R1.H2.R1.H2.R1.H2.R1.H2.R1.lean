import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators

-- Bound the initial valuation after removing the q-part of the exponent.
def H1 : Prop :=
  ∀ q : ℕ, ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_odd := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
    let c_odd := ∏ q ∈ R_odd, q ^ n.factorization q
    4 ≤ S.card → 3 ∈ R_odd → 5 ≤ n.factorization 2 →
    (∏ q ∈ R_odd, (1 + q)) ∣ (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) →
    (∏ q ∈ R_odd, (1 + q ^ n.factorization q)).factorization 2 =
      ∑ q ∈ R_odd, (1 + q).factorization 2 →
    225 * (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) ≤ 238 * c_odd →
    q ∈ R_odd → ∀ p ∈ n.primeFactors,
      let a := n.factorization p
      (1 + p ^ (a / q ^ a.factorization q)).factorization q ≤ E

-- Bound the number of q-power lifts for a contributing prime.
def H2 : Prop :=
  ∀ q : ℕ, ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_odd := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
    let c_odd := ∏ q ∈ R_odd, q ^ n.factorization q
    4 ≤ S.card → 3 ∈ R_odd → 5 ≤ n.factorization 2 →
    (∏ q ∈ R_odd, (1 + q)) ∣ (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) →
    (∏ q ∈ R_odd, (1 + q ^ n.factorization q)).factorization 2 =
      ∑ q ∈ R_odd, (1 + q).factorization 2 →
    225 * (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) ≤ 238 * c_odd →
    q ∈ R_odd → ∀ p ∈ n.primeFactors,
      0 < (1 + p ^ n.factorization p).factorization q → (n.factorization p).factorization q ≤ E

-- Each q-power lift increases a positive valuation by one for odd prime q.
def H3 : Prop :=
  ∀ q p a : ℕ, q.Prime → q ≠ 2 → 0 < a →
    (1 + p ^ a).factorization q ≤
      (1 + p ^ (a / q ^ a.factorization q)).factorization q + a.factorization q

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hbase hlifts hlift q
  obtain ⟨B, hB⟩ := hbase q
  obtain ⟨L, hL⟩ := hlifts q
  refine ⟨B + L, ?_⟩
  intro n hn S R c hs hthree htwo hdiv hval hratio hq p hp
  by_cases hpos : 0 < (1 + p ^ n.factorization p).factorization q
  · have hb := hB n hn hs hthree htwo hdiv hval hratio hq p hp
    have he := hL n hn hs hthree htwo hdiv hval hratio hq p hp hpos
    have hmem := Finset.mem_filter.mp hq
    have hqp := Nat.prime_of_mem_primeFactors hmem.1
    have ha : 0 < n.factorization p := by
      exact Finsupp.mem_support_iff.mp (by simpa using hp) |> Nat.pos_of_ne_zero
    exact (hlift q p _ hqp hmem.2.1 ha).trans (Nat.add_le_add hb he)
  · omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
