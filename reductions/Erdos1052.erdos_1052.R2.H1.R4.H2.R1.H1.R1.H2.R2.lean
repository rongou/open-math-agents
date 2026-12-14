import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H1_R1_H2_R2

-- Uniform control of the prime bases in the repeated odd-exponent part.
def H1 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let T := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
    4 ≤ S.card → 3 ∉ T → 4 ≤ n.factorization 2 →
    ∀ q ∈ T, q ≤ P

-- For each fixed base the multiplicity is bounded, with dependence on the base.
def H2 : Prop :=
  ∀ q : ℕ, ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let T := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
    4 ≤ S.card → 3 ∉ T → 4 ≤ n.factorization 2 →
    q ∈ T → n.factorization q ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H1_R1.H2 := by
  classical
  intro hb he
  obtain ⟨P, hP⟩ := hb
  choose E hE using he
  refine ⟨1 + ∑ r ∈ Finset.range (P + 1), r ^ E r, ?_⟩
  intro n hn S T hS hthree htwo q hq
  have hmem : q ∈ Finset.range (P + 1) := Finset.mem_range.mpr
    (Nat.lt_succ_of_le (hP n hn hS hthree htwo q hq))
  have hpos := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos
  have hpow := Nat.pow_le_pow_right hpos (hE q n hn hS hthree htwo hq)
  have hsum := Finset.single_le_sum
    (f := fun r : ℕ => r ^ E r) (fun r _ => Nat.zero_le _) hmem
  exact (Nat.div_le_self _ _).trans (Nat.add_le_add_left (hpow.trans hsum) 1)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H1_R1_H2_R2
