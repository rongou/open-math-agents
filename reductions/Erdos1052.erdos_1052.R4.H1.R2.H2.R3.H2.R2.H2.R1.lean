import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R2_H2_R1

/-- For an odd prime, a square divisor of a power plus one either divides
the exponent at the prime level or gives a Fermat congruence modulo the square. -/
def H1 : Prop :=
  ∀ p q e : ℕ, p.Prime → p ≠ 2 → p^2 ∣ 1 + q^e →
    p ∣ e ∨ q^(p-1) % (p^2) = 1

/-- Bands contributed by primes dividing the source exponent. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ((n.primeFactors.filter (fun p => ∃ q ∈ n.primeFactors,
      p ∣ n.factorization q ∧ p ∣ 1 + q^n.factorization q)).image Nat.log2).card ≤ A

/-- Bands contributed by odd primes with an exceptional Fermat congruence
at a source whose component they divide. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ((n.primeFactors.filter (fun p => p ≠ 2 ∧ ∃ q ∈ n.primeFactors,
      q^(p-1) % (p^2) = 1 ∧ p ∣ 1 + q^n.factorization q)).image Nat.log2).card ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R2.H2 := by
  rintro liftSquare ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨1 + (A+B), fun n hn => ?_⟩
  classical
  let S := n.primeFactors
  let U := S.filter (fun p => ∃ q ∈ S,
    p ∣ n.factorization q ∧ p ∣ 1 + q^n.factorization q)
  let V := S.filter (fun p => p ≠ 2 ∧ ∃ q ∈ S,
    q^(p-1) % (p^2) = 1 ∧ p ∣ 1 + q^n.factorization q)
  have sub : S.filter (fun p => ∃ q ∈ S, p^2 ∣ 1 + q^n.factorization q) ⊆
      {2} ∪ (U ∪ V) := by
    intro p hp
    obtain ⟨pm,q,qm,sq⟩ := Finset.mem_filter.mp hp
    by_cases he : p = 2
    · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr he)
    apply Finset.mem_union_right
    have dv := dvd_trans (show p ∣ p^2 by simp [pow_two]) sq
    rcases liftSquare p q _ (Nat.mem_primeFactors.mp pm).1 he sq with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨pm,q,qm,h,dv⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨pm,he,q,qm,h,dv⟩)
  have bound := Finset.card_le_card (Finset.image_subset_image (f := Nat.log2) sub)
  rw [Finset.image_union, Finset.image_union] at bound
  apply bound.trans
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add
  · simp
  · exact (Finset.card_union_le _ _).trans (Nat.add_le_add (ha n hn) (hb n hn))

end OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R2_H2_R1
