import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R4_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R4_H2_R2_H2_R1

-- Count the distinct valuations of the shifted prime powers.
def H1 : Prop :=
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
      (n.primeFactors.image fun p => (1 + p ^ n.factorization p).factorization 2).card ≤ K

-- Bound the multiplicity of each valuation uniformly in its level.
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
      ∀ t : ℕ, (n.primeFactors.filter fun p =>
        (1 + p ^ n.factorization p).factorization 2 = t).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R4_H2_R2.H2 := by
  rintro ⟨C, levels, hlevels⟩ ⟨D, width, hwidth⟩
  refine ⟨C + D, levels * width, ?_⟩
  intro n hn q hq hlarge hgap hbudget hshift hsupply
  let v (p : ℕ) := (1 + p ^ n.factorization p).factorization 2
  have hl : (n.primeFactors.image v).card ≤ levels :=
    hlevels n hn q hq hlarge (by omega) hbudget hshift hsupply
  have hw : ∀ t, (n.primeFactors.filter fun p => v p = t).card ≤ width :=
    hwidth n hn q hq hlarge (by omega) hbudget hshift hsupply
  calc
    n.primeFactors.card = _ := Finset.card_eq_sum_card_image v n.primeFactors
    _ ≤ ∑ _t ∈ n.primeFactors.image v, width := Finset.sum_le_sum fun t _ => hw t
    _ = (n.primeFactors.image v).card * width := by simp
    _ ≤ levels * width := Nat.mul_le_mul_right width hl

end OMA.R_Erdos1052_erdos_1052_R5_H2_R4_H2_R2_H2_R1
