import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R4_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R4_H2_R2_H2_R2

-- Each odd support prime needs a supplier among the shifted prime powers.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ 1 + ∑ p ∈ (n.primeFactors.filter fun p => ((1 + p ^ n.factorization p).primeFactors.erase 2).Nonempty),
      ((1 + p ^ n.factorization p).primeFactors.erase 2).card

-- Bound the number of shifts with a nontrivial odd part.
def H2 : Prop :=
  ∃ C K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors.erase 2,
      2 * padicValNat 2 n < q →
      (1 + q ^ n.factorization q).factorization 2 + C < padicValNat 2 n →
      (1 + q ^ n.factorization q).factorization 2 + ((n.primeFactors.erase 2).erase q).card ≤
        padicValNat 2 n + 1 →
      ((n.factorization q = 1 ∧
        ((1 + q).factorization 2).Prime ∧
        q = 2 ^ (1 + q).factorization 2 - 1 ∧
        q % 4 = 3 ∧
        2 * padicValNat 2 n + 2 ≤ 2 ^ (1 + q).factorization 2) ∨
       (∃ r ∈ (n.primeFactors.erase 2).erase q,
        r ∣ (1 + q ^ n.factorization q) / 2 ^ (1 + q ^ n.factorization q).factorization 2 ∧
        2 ^ (1 + q ^ n.factorization q).factorization 2 * r ≤ 1 + q ^ n.factorization q)) →
      q ^ n.factorization q ∣ (∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p)) →
      (n.primeFactors.filter fun p => ((1 + p ^ n.factorization p).primeFactors.erase 2).Nonempty).card ≤ K

-- Bound the number of distinct odd recipients of any one shift.
def H3 : Prop :=
  ∃ C K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors.erase 2,
      2 * padicValNat 2 n < q →
      (1 + q ^ n.factorization q).factorization 2 + C < padicValNat 2 n →
      (1 + q ^ n.factorization q).factorization 2 + ((n.primeFactors.erase 2).erase q).card ≤
        padicValNat 2 n + 1 →
      ((n.factorization q = 1 ∧
        ((1 + q).factorization 2).Prime ∧
        q = 2 ^ (1 + q).factorization 2 - 1 ∧
        q % 4 = 3 ∧
        2 * padicValNat 2 n + 2 ≤ 2 ^ (1 + q).factorization 2) ∨
       (∃ r ∈ (n.primeFactors.erase 2).erase q,
        r ∣ (1 + q ^ n.factorization q) / 2 ^ (1 + q ^ n.factorization q).factorization 2 ∧
        2 ^ (1 + q ^ n.factorization q).factorization 2 * r ≤ 1 + q ^ n.factorization q)) →
      q ^ n.factorization q ∣ (∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p)) →
      ∀ p ∈ n.primeFactors, ((1 + p ^ n.factorization p).primeFactors.erase 2).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R5_H2_R4_H2_R2.H2 := by
  intro cover sources width
  obtain ⟨C, B, hb⟩ := sources
  obtain ⟨D, W, hw⟩ := width
  refine ⟨max C D, 1 + B * W, ?_⟩
  intro n hn q hq hl hd ht hs hi
  have hc := Nat.le_max_left C D
  have he := Nat.le_max_right C D
  have hB := hb n hn q hq hl (by omega) ht hs hi
  have hW := hw n hn q hq hl (by omega) ht hs hi
  apply (cover n hn).trans
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ p ∈ (n.primeFactors.filter fun p => ((1 + p ^ n.factorization p).primeFactors.erase 2).Nonempty), W := by
      apply Finset.sum_le_sum
      intro p hp
      exact hW p (Finset.mem_filter.mp hp).1
    _ ≤ B * W := by simpa using Nat.mul_le_mul_right W hB

end OMA.R_Erdos1052_erdos_1052_R5_H2_R4_H2_R2_H2_R2
