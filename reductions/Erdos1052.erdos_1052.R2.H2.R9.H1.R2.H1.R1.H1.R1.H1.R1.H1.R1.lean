import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1

/-- Multiples of three among the shifts consume the valuation at three
on the right of the product identity. -/
def H1 : Prop :=
  ∀ (c a U : ℕ) (S : Finset ℕ), Odd c → (∀ p ∈ S, p.Prime) →
    U*(∏ p ∈ S, (1+p)) = (2*(2^a*c))*∏ p ∈ S, p →
    (S.filter (fun p => 3 ∣ 1+p)).card ≤ c.factorization 3 + 1

/-- Restrict both endpoints to shifts coprime to three. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let z := 2^a*c
      let U := ∏ q ∈ z.primeFactors, (1+q^z.factorization q)
      Even a → (c=3^7*139^2 → 4∣a) → a%12≠6 → 5≤a →
      4≤S.card → S⊆Finset.Icc 3 U → (∀ p ∈ S, p.Prime ∧ ¬p∣z) →
      U*(∏ p ∈ S, (1+p))=(2*z)*∏ p ∈ S, p →
        ∀ (A : Finset ℕ) (f : ℕ → ℕ), A ⊆ S → A.image f ⊆ S →
          Disjoint A (A.image f) → Set.InjOn f A →
          (∀ p ∈ A, f p ∣ 1+p) → (∀ p ∈ A, ¬3 ∣ 1+p) → (∀ p ∈ A, ¬3 ∣ 1+f p) → A.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro budget restricted c oc hc
  obtain ⟨B, hB⟩ := restricted c oc hc
  refine ⟨B + 2*(c.factorization 3 + 1), ?_⟩
  intro a S z U he hs hm ha hn sub primes eqn A f hA hf hd hi hdiv
  classical
  let E := S.filter (fun p => 3 ∣ 1+p)
  let D := A.filter (fun p => f p ∈ E)
  let G := (A \ E) \ D
  have ga : G ⊆ A := fun p hp => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
  have gi : G.image f ⊆ A.image f := Finset.image_subset_image ga
  have good : G.card ≤ B := by
    apply hB a S he hs hm ha hn sub primes eqn G f (ga.trans hA) (gi.trans hf)
      (hd.mono ga gi) (hi.mono ga) (fun p hp => hdiv p (ga hp))
    · intro p hp h
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).2
        (Finset.mem_filter.mpr ⟨hA (ga hp), h⟩)
    · intro p hp h
      exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨ga hp,
        Finset.mem_filter.mpr ⟨hf (Finset.mem_image_of_mem f (ga hp)), h⟩⟩)
  have dsub : D ⊆ A := Finset.filter_subset _ _
  have dim : D.image f ⊆ E := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact (Finset.mem_filter.mp hp).2
  have dc : D.card ≤ E.card := by
    rw [← Finset.card_image_of_injOn (hi.mono dsub)]
    exact Finset.card_le_card dim
  have cover : A ⊆ (G ∪ D) ∪ E := by
    intro p hp
    by_cases e : p ∈ E
    · exact Finset.mem_union_right _ e
    by_cases d : p ∈ D
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ d)
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hp,e⟩,d⟩))
  have ec : E.card ≤ c.factorization 3 + 1 :=
    budget c a U S oc (fun p hp => (primes p hp).1) eqn
  have := Finset.card_le_card cover
  have := Finset.card_union_le (G ∪ D) E
  have := Finset.card_union_le G D
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
