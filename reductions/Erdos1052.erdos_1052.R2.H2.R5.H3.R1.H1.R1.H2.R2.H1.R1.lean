import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1_H2_R2_H1_R1

/-- Each shift divisible by three spends one unit of the three-adic valuation. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * ∏ p ∈ S, p →
      4 ∣ a →
      (S.filter (fun q => 3 ∣ 1 + q)).card ≤ c.factorization 3 + 1

/-- On shifts coprime to three, cover all eligible incidences by boundedly many endpoints. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let K := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * ∏ p ∈ S, p →
      4 ∣ a →
      ∃ L R : Finset ℕ, L.card + R.card ≤ B ∧
        ∀ q ∈ S, ¬ 3 ∣ 1 + q → ∀ p : ℕ, p.Prime → p ∣ 1 + q →
          ordCompl[2] (1 + p) = 1 → ¬ p ∣ K → q ∈ L ∨ p ∈ R

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1_H2_R2.H1 := by
  classical
  intro hthree hcover c hc hp
  obtain ⟨B, hb⟩ := hcover c hc hp
  refine ⟨c.factorization 3 + 1 + B, ?_⟩
  intro a S
  dsimp only
  intro ha hs hi hpr he hd T hT f hf hrep
  obtain ⟨L, R, hsize, hcov⟩ := hb a S ha hs hi hpr he hd
  let A := S.filter (fun q => 3 ∣ 1 + q)
  let U := T.filter (fun q => q ∉ A ∧ q ∉ L)
  have hA : A.card ≤ c.factorization 3 + 1 := hthree c hc hp a S ha hs hi hpr he hd
  have hU : U.card ≤ R.card := by
    apply Finset.card_le_card_of_injOn f
    · intro q hq
      obtain ⟨hqT, hqa, hql⟩ := Finset.mem_filter.mp hq
      obtain ⟨hprime, hdvd, ho, hk⟩ := hrep q hqT
      exact (hcov q (hT hqT) (fun h => hqa (Finset.mem_filter.mpr ⟨hT hqT, h⟩))
        (f q) hprime hdvd ho hk).resolve_left hql
    · intro q hq r hr hh
      exact hf (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hr).1 hh
  have sub : T ⊆ (A ∪ L) ∪ U := by
    intro q hq
    by_cases h : q ∈ A ∪ L
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, by simpa using h⟩)
  have ht := Finset.card_le_card sub
  have h₁ := Finset.card_union_le (A ∪ L) U
  have h₂ := Finset.card_union_le A L
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H1_R1_H2_R2_H1_R1
