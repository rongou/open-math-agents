import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1

open scoped BigOperators

-- All eligible repeated odd prime bases belong to one finite set.
def H1 : Prop :=
  ∃ P : Finset ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_odd := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
    let c_odd := ∏ q ∈ R_odd, q ^ n.factorization q
    4 ≤ S.card → 3 ∈ R_odd → 5 ≤ n.factorization 2 →
    (∏ q ∈ R_odd, (1 + q)) ∣ (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) →
    (∏ q ∈ R_odd, (1 + q ^ n.factorization q)).factorization 2 =
      ∑ q ∈ R_odd, (1 + q).factorization 2 →
    225 * (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) ≤ 238 * c_odd →
    R_odd ⊆ P

-- For each fixed base, its exponents across eligible numbers are bounded.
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
    q ∈ R_odd → n.factorization q ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1.H2 := by
  intro hP hE
  obtain ⟨P, hP⟩ := hP
  choose E hE using hE
  refine ⟨∏ q ∈ P, (1 + q) ^ E q, ?_⟩
  intro n hn S R c hs hthree htwo hd hv ha
  let T := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
  have hsub : T ⊆ P := hP n hn hs hthree htwo hd hv ha
  change (∏ q ∈ T, ((1 + q ^ n.factorization q) / (1 + q))) ≤ _
  calc
    _ ≤ ∏ q ∈ T, (1 + q) ^ E q := by
      apply Finset.prod_le_prod'
      intro q hq
      have hex := hE q n hn hs hthree htwo hd hv ha hq
      have hpos : 0 < q ^ n.factorization q :=
        pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _
      apply (Nat.div_le_of_le_mul ?_).trans
        ((Nat.pow_le_pow_left (show q ≤ 1 + q by omega) _).trans
          (Nat.pow_le_pow_right (by omega : 0 < 1 + q) hex))
      have hqp := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos
      nlinarith [Nat.mul_le_mul hqp hpos]
    _ ≤ ∏ q ∈ P, (1 + q) ^ E q := by
      apply Finset.prod_le_prod_of_subset_of_one_le' hsub
      intro q _ _
      exact Nat.one_le_pow _ _ (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1
