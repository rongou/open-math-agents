import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1_H2_R2

-- If all singleton primes in the residue class escape a fixed initial
-- interval, their product cannot cross the mass threshold.
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ∈ n.primeFactors →
    ¬ 3 ∣ n → 4 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p % 3 = 1 → n.factorization p = 1 → B < p) →
    (∏ p ∈ n.primeFactors.filter (fun p => p % 3 = 1 ∧ n.factorization p = 1),
      (1 + 1 / (p : ℚ))) ≤ 3 / 2

-- Fix a singleton prime. Finiteness here can use the extra divisor p+1
-- of the unitary divisor sum and the exact valuation at p.
def H2 : Prop :=
  ∀ p : ℕ, Set.Finite {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧
    5 ∈ n.primeFactors ∧ ¬ 3 ∣ n ∧ 4 ≤ padicValNat 2 n ∧
    p ∈ n.primeFactors ∧ p % 3 = 1 ∧ n.factorization p = 1 ∧
    (3 / 2 : ℚ) < (∏ q ∈ n.primeFactors.filter
      (fun q => q % 3 = 1 ∧ n.factorization q = 1), (1 + 1 / (q : ℚ)))}

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1.H2 := by
  classical
  intro ⟨B, hB⟩ hf
  have hfin := (Set.finite_Iic B).biUnion fun p _ => hf p
  obtain ⟨K, hK⟩ := (hfin.image (fun n : ℕ => n.primeFactors.card)).bddAbove
  refine ⟨K, ?_⟩
  intro n hn h5 h3 ha hm
  have hx : ¬ ∀ p ∈ n.primeFactors, p % 3 = 1 → n.factorization p = 1 → B < p :=
    fun h => (not_le_of_gt hm) (hB n hn h5 h3 ha h)
  push_neg at hx
  obtain ⟨p, hp, hr, he, hb⟩ := hx
  exact hK ⟨n, Set.mem_biUnion (x := p) (Set.mem_Iic.mpr hb)
    ⟨hn, h5, h3, ha, hp, hr, he, hm⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1_H2_R2
