import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1

-- A square supplied by a single unitary divisor sum.
def H1 : Prop :=
  ∃ S : Finset ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    50 ≤ padicValNat 2 n → padicValNat 2 n % 20 = 10 →
    (∀ r ∈ n.primeFactors, r ≠ 2 → r ^ n.factorization r % 3 = 1) →
    25 ∣ n → 41 ^ 2 ∣ n →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors,
      2 ≤ (q ^ n.factorization q + 1).factorization p → p ∈ S

-- A prime supplied by two distinct unitary divisor sums.
def H2 : Prop :=
  ∃ S : Finset ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    50 ≤ padicValNat 2 n → padicValNat 2 n % 20 = 10 →
    (∀ r ∈ n.primeFactors, r ≠ 2 → r ^ n.factorization r % 3 = 1) →
    25 ∣ n → 41 ^ 2 ∣ n →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors,
      q ≠ r → 0 < (q ^ n.factorization q + 1).factorization p →
      0 < (r ^ n.factorization r + 1).factorization p → p ∈ S

-- Odd-prime valuations of the unitary divisor sum identity.
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ p ∈ n.primeFactors, p ≠ 2 →
    n.factorization p = ∑ q ∈ n.primeFactors, (q ^ n.factorization q + 1).factorization p

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  rintro ⟨S, hs⟩ ⟨T, ht⟩ balance
  refine ⟨S ∪ T, ?_⟩
  intro n hn ha hb hm h25 h41 p hp ho he
  have prime := Nat.prime_of_mem_primeFactors hp
  let v := fun q : ℕ => (q ^ n.factorization q + 1).factorization p
  have total : 2 ≤ ∑ q ∈ n.primeFactors, v q := (balance n hn p hp ho) ▸ he
  by_cases big : ∃ q ∈ n.primeFactors, 2 ≤ v q
  · obtain ⟨q, hq, hv⟩ := big
    exact Finset.mem_union_left T (hs n hn ha hb hm h25 h41 p prime ho q hq hv)
  obtain ⟨q, hq, hv⟩ : ∃ q ∈ n.primeFactors, 0 < v q := by
    by_contra! hz
    have zero := Finset.sum_eq_zero (s := n.primeFactors) (f := v)
      (fun r hr => Nat.eq_zero_of_le_zero (hz r hr))
    omega
  by_cases other : ∃ r ∈ n.primeFactors, r ≠ q ∧ 0 < v r
  · obtain ⟨r, hr, hne, hw⟩ := other
    exact Finset.mem_union_right S (ht n hn ha hb hm h25 h41 p prime ho r hr q hq hne hw hv)
  have single : ∑ r ∈ n.primeFactors, v r = v q := by
    apply Finset.sum_eq_single_of_mem q hq
    intro r hr hne
    by_contra! hpos
    exact other ⟨r, hr, hne, Nat.pos_of_ne_zero hpos⟩
  exact (big ⟨q, hq, single ▸ total⟩).elim

end OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1
