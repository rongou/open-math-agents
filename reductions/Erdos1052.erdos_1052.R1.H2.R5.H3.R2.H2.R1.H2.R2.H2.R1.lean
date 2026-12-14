import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1_H2_R2_H2_R1

-- At fixed singleton prime, bound the exponent of two in the high-product family.
def H1 : Prop :=
  ∀ p : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    5 ∈ n.primeFactors → ¬ 3 ∣ n → 4 ≤ padicValNat 2 n →
    p ∈ n.primeFactors → p % 3 = 1 → n.factorization p = 1 →
    (3 / 2 : ℚ) < (∏ q ∈ n.primeFactors.filter
      (fun q => q % 3 = 1 ∧ n.factorization q = 1), (1 + 1 / (q : ℚ))) →
    padicValNat 2 n ≤ A

-- Each odd prime power contributes an even factor to the unitary sum, which is twice n.
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ padicValNat 2 n + 2

-- With bounded support size, the product of the abundancy factors admits
-- only finitely many exact representations of two by distinct prime powers.
def H3 : Prop :=
  ∀ K : ℕ, Set.Finite {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card ≤ K}

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1_H2_R2.H2 := by
  intro bound count finiteSupport p
  obtain ⟨A, hA⟩ := bound p
  apply (finiteSupport (A + 2)).subset
  intro n hn
  obtain ⟨hu, h5, h3, ha, hp, hr, he, hm⟩ := hn
  exact ⟨hu, (count n hu).trans (Nat.add_le_add_right (hA n hu h5 h3 ha hp hr he hm) 2)⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1_H2_R2_H2_R1
