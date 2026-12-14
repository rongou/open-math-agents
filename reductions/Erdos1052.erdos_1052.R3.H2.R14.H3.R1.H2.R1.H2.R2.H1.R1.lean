import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H2_R1_H2_R2_H1_R1

-- Prime divisibility in the unitary divisor-sum product supplies every prime above three.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, 3 < p → ∃ q ∈ n.primeFactors,
      p ∣ q ^ n.factorization q + 1 ∧ (1 < n.factorization q ∨
        (n.factorization q = 1 ∧ p < q))

-- Count the bases of the higher prime powers.
def H2 : Prop :=
  ∃ K : ℕ, ∀ n P r : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → 3 ≤ r → r < P → Odd (n.factorization r) →
    P ∣ 1 + r ^ n.factorization r → ¬ P ∣ 1 + r →
    (n.primeFactors.filter (fun q => 1 < n.factorization q)).card ≤ K

-- Bound the number of distinct prime divisors contributed by each such base.
def H3 : Prop :=
  ∃ L : ℕ, ∀ n P r : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → 3 ≤ r → r < P → Odd (n.factorization r) →
    P ∣ 1 + r ^ n.factorization r → ¬ P ∣ 1 + r →
    ∀ q ∈ n.primeFactors, 1 < n.factorization q →
      (q ^ n.factorization q + 1).primeFactors.card ≤ L

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H2_R1_H2_R2.H1 := by
  classical
  rintro hs ⟨K, hK⟩ ⟨L, hL⟩
  refine ⟨4 + K * L, ?_⟩
  intro n P r hn hP hm hr hr3 hlt he hd hne
  let bases := n.primeFactors.filter (fun q => 1 < n.factorization q)
  let factors := fun q : ℕ => (q ^ n.factorization q + 1).primeFactors
  have hk : bases.card ≤ K := hK n P r hn hP hm hr hr3 hlt he hd hne
  have hl (q) (hq : q ∈ bases) : (factors q).card ≤ L := by
    obtain ⟨hq, hex⟩ := Finset.mem_filter.mp hq
    exact hL n P r hn hP hm hr hr3 hlt he hd hne q hq hex
  apply le_trans (Finset.card_le_card (t := Finset.range 4 ∪ bases.biUnion factors) ?_)
  · calc
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ 4 + ∑ q ∈ bases, (factors q).card := by
        simpa using Nat.add_le_add_left (Finset.card_biUnion_le (s := bases) (t := factors)) 4
      _ ≤ 4 + ∑ _q ∈ bases, L := Nat.add_le_add_left (Finset.sum_le_sum hl) 4
      _ ≤ 4 + K * L := by simpa using Nat.add_le_add_left (Nat.mul_le_mul_right L hk) 4
  · intro p hp
    obtain ⟨hp, hroot⟩ := Finset.mem_filter.mp hp
    by_cases hsmall : p < 4
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hsmall)
    obtain ⟨q, hq, hdq, hex | ⟨hone, hpq⟩⟩ := hs n hn p hp (by omega)
    · apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      exact ⟨q, Finset.mem_filter.mpr ⟨hq, hex⟩, Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp, hdq, Nat.succ_ne_zero _⟩⟩
    · exact (hroot ⟨q, hq, hone, hpq, by simpa [hone] using hdq⟩).elim

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H2_R1_H2_R2_H1_R1
