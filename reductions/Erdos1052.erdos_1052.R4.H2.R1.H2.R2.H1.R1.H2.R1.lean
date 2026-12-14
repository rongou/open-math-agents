import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H1_R1_H2_R1

/-- At a prime dividing the denominator, the alternating geometric sum
reduces to its number of terms. -/
def H1 : Prop :=
  ∀ q e p : ℕ, Odd e → p.Prime → p ∣ 1 + q →
    p ∣ (1 + q ^ e) / (1 + q) → p ∣ e

/-- Count the distinct common prime divisors of a base plus one and its
exponent over the eligible components. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime ∧ ∃ q ∈ n.primeFactors,
      q ≠ 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
      p ∣ 1 + q ∧ p ∣ n.factorization q) → U.card ≤ A

/-- Count prime divisors of component sums for which the base is
not minus one modulo the divisor. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime ∧ ∃ q ∈ n.primeFactors,
      q ≠ 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
      ¬ p ∣ 1 + q ∧ p ∣ 1 + q ^ n.factorization q) → U.card ≤ C

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H1_R1.H2 := by
  rintro hlocal ⟨A, hA⟩ ⟨C, hC⟩
  refine ⟨A + C, ?_⟩
  intro n hn
  intro f T hT he hi _
  let S := T.filter (fun q => f q ∣ 1 + q)
  let V := T.filter (fun q => ¬ f q ∣ 1 + q)
  have hp (q : ℕ) (hq : q ∈ T) := OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2.quotient_prime
    (Nat.prime_of_mem_primeFactors (hT hq)) (he q hq).1 (he q hq).2.1 (he q hq).2.2
  have hs : (S.image f).card ≤ A := by
    apply hA n hn
    intro p h
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨ht, hdiv⟩ := Finset.mem_filter.mp hq
    obtain ⟨hne, hge, ho⟩ := he q ht
    exact ⟨(hp q ht).1, q, hT ht, hne, hge, ho, hdiv,
      hlocal q _ _ ho (hp q ht).1 hdiv (Nat.minFac_dvd _)⟩
  have hv : (V.image f).card ≤ C := by
    apply hC n hn
    intro p h
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨ht, hnd⟩ := Finset.mem_filter.mp hq
    obtain ⟨hne, hge, ho⟩ := he q ht
    exact ⟨(hp q ht).1, q, hT ht, hne, hge, ho, hnd, (hp q ht).2.2⟩
  have hcover : T.image f ⊆ S.image f ∪ V.image f := by
    intro p h
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
    by_cases h : f q ∣ 1 + q
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hq, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hq, h⟩))
  calc
    T.card = (T.image f).card := (Finset.card_image_of_injOn hi).symm
    _ ≤ _ := Finset.card_le_card hcover
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ A + C := Nat.add_le_add hs hv

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H1_R1_H2_R1
