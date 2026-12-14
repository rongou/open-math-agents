import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R3

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R3_H2_R1

/-- Bound the number of possible divisor indices for an even exponent component. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, p ≠ 2 → Even (n.factorization p) →
      (2 * n.factorization p).divisors.card ≤ A

/-- Bound the multiplicity of a single multiplicative order among the eligible
prime divisors of a component sum. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun q => q ≠ 2 ∧ Even (n.factorization q))
    ∀ p ∈ S, ∀ d : ℕ,
      (S.filter (fun q => q ∣ 1 + p ^ n.factorization p ∧ orderOf (p : ZMod q) = d)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R3.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, fun n hn p hp => ?_⟩
  let S := n.primeFactors.filter (fun q => q ≠ 2 ∧ Even (n.factorization q))
  let D := (2 * n.factorization p).divisors
  let F := fun d : ℕ => S.filter
    (fun q => q ∣ 1 + p ^ n.factorization p ∧ orderOf (p : ZMod q) = d)
  obtain ⟨hpN, hpOdd, hpEven⟩ := Finset.mem_filter.mp hp
  have he : n.factorization p ≠ 0 := by
    rw [← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hpN
  have hsub : S.filter (fun q => q ∣ 1 + p ^ n.factorization p) ⊆ D.biUnion F := by
    intro q hq
    obtain ⟨hqS, hd⟩ := Finset.mem_filter.mp hq
    have hz := (ZMod.natCast_eq_zero_iff (1 + p ^ n.factorization p) q).mpr hd
    push_cast at hz
    have hneg : (p : ZMod q) ^ n.factorization p = -1 := by
      exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hz)
    have hord : orderOf (p : ZMod q) ∣ 2 * n.factorization p := by
      apply orderOf_dvd_of_pow_eq_one
      rw [two_mul, pow_add, hneg, neg_one_mul, neg_neg]
    exact Finset.mem_biUnion.mpr ⟨_, Nat.mem_divisors.mpr ⟨hord, by positivity⟩,
      Finset.mem_filter.mpr ⟨hqS, hd, rfl⟩⟩
  calc
    _ ≤ (D.biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ d ∈ D, (F d).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ D, B := Finset.sum_le_sum (fun d _ => hB n hn p hp d)
    _ = D.card * B := by simp
    _ ≤ A * B := Nat.mul_le_mul_right B (hA n hn p hpN hpOdd hpEven)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R3_H2_R1
