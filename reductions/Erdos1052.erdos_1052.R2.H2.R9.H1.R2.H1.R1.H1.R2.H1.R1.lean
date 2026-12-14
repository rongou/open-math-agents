import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R2_H1_R1

/-! Orient a pair from a shifted prime to an odd prime divisor of its successor. -/

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let z := 2^a*c
      let U := ∏ q ∈ z.primeFactors, (1+q^z.factorization q)
      Even a → (c=3^7*139^2 → 4∣a) → a%12≠6 → 5≤a →
      4≤S.card → S⊆Finset.Icc 3 U → (∀ p ∈ S, p.Prime ∧ ¬p∣z) →
      U*(∏ p ∈ S, (1+p))=(2*z)*∏ p ∈ S, p →
        ∀ (A : Finset ℕ) (f : ℕ → ℕ), A ⊆ S → A.image f ⊆ S →
          Disjoint A (A.image f) → Set.InjOn f A →
          (∀ p ∈ A, f p ∣ 1+p) → A.card ≤ B

/-- The product identity puts every odd divisor of a shift in the core or in S. -/
def H2 : Prop :=
  ∀ (c a U : ℕ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) →
    U*(∏ p ∈ S, (1+p)) = (2*(2^a*c))*∏ p ∈ S, p →
    ∀ p ∈ S, ∀ r ∈ (1+p).primeFactors, Odd r → r ∣ c ∨ r ∈ S

/-- A maximal family of disjoint pairs controls shifts avoiding the core.
Its endpoints cover the edges, and each source endpoint needs at most one
additional divisor to meet its own shift. -/
def H3 : Prop :=
  ∀ (c B : ℕ) (S : Finset ℕ), 0 < c → (∀ p ∈ S, p.Prime ∧ Odd p) →
    (∀ p ∈ S, ∀ r ∈ (1+p).primeFactors, Odd r → r ∣ c ∨ r ∈ S) →
    (∀ (A : Finset ℕ) (f : ℕ → ℕ), A ⊆ S → A.image f ⊆ S →
      Disjoint A (A.image f) → Set.InjOn f A →
      (∀ p ∈ A, f p ∣ 1+p) → A.card ≤ B) →
    ∃ T : Finset ℕ, T.card ≤ c.primeFactors.card + 4*B ∧
      (∀ r ∈ T, r.Prime ∧ Odd r) ∧
      ∀ p ∈ S, (∃ r ∈ (1+p).primeFactors, Odd r) → ∃ r ∈ T, r ∣ 1+p

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R2.H1 := by
  intro matching support covering c oc hc
  obtain ⟨B, hB⟩ := matching c oc hc
  refine ⟨c.primeFactors.card + 4*B, ?_⟩
  intro a S z U he hs hm ha hn sub primes eqn
  apply covering c B S oc.pos
  · intro p hp
    have h := (primes p hp).1
    have lower := (Finset.mem_Icc.mp (sub hp)).1
    exact ⟨h, h.odd_of_ne_two (by omega)⟩
  · exact support c a U S (fun p hp => (primes p hp).1) eqn
  · exact hB a S he hs hm ha hn sub primes eqn

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R2_H1_R1
