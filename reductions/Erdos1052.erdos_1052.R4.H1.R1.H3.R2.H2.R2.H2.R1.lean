import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R2_H2_R1

/-- Distinct prime divisors with a common positive order each contribute
at least the order plus one to the common divisor. -/
def H1 : Prop :=
  ∀ n q d : ℕ, 0 < n → 1 < q → 0 < d →
    (d + 1) ^ (n.primeFactors.filter (fun p => orderOf (q : ZMod p) = d)).card ≤
      Nat.gcd n (q ^ d - 1)

/-- Polynomial growth in the order parameter for the part of the
power difference supported on a unitary perfect number. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
      ∀ d ∈ (2 * n.factorization q).divisors,
        Nat.gcd n (q ^ d - 1) ≤ (d + 1) ^ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R2.H2 := by
  classical
  rintro h ⟨K, hK⟩
  refine ⟨K, fun n hn q hq hodd he d hd => ?_⟩
  have hdpos := Nat.pos_of_mem_divisors hd
  have hpow := (h n q d hn.2 (Nat.prime_of_mem_primeFactors hq).one_lt hdpos).trans
    (hK n hn q hq hodd he d hd)
  apply le_trans (Finset.card_le_card (t := n.primeFactors.filter
    (fun p => orderOf (q : ZMod p) = d)) ?_)
  · exact (Nat.pow_le_pow_iff_right (by omega : 1 < d + 1)).mp hpow
  · intro p hp
    obtain ⟨hp, _, _, ho⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp, ho⟩

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R2_H2_R1
