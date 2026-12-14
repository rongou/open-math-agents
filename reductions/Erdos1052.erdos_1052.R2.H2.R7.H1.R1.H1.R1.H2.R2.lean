import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1_H2_R2

-- A Mersenne prime that divides a power of two plus one cannot be one modulo three.
def H1 : Prop :=
  ∀ p a : ℕ, p.Prime → p % 3 = 1 → p ∣ 2^a + 1 →
    ∃ q ∈ (p+1).primeFactors, q ≠ 2

-- Drop successors charged to the core. Each remaining odd factor can be used
-- only once, since the product on the right is squarefree away from the core.
def H2 : Prop :=
  ∀ (c b : ℕ) (S R : Finset ℕ), c ≠ 0 → R ⊆ S →
    (∀ p ∈ S, p.Prime) →
    (∏ p ∈ R, (p+1)) ∣ (2^b * c) * (∏ p ∈ S, p) →
    (∀ p ∈ R, ∃ q ∈ (p+1).primeFactors, q ≠ 2) →
    ∃ T ⊆ R, ∃ f : ℕ → ℕ, Set.InjOn f (T : Set ℕ) ∧
      (∀ p ∈ T, f p ∈ S ∧ f p ∣ p+1 ∧ f p ≠ 2) ∧
      R.card ≤ c.primeFactorsList.length + T.card

-- Bound the number of disjoint successor-factor assignments in a solution.
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ k h : ℕ, 2 ≤ k ∧ 2 ≤ h ∧ c = 19^k * 181^h) →
    let U := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ), 5 ≤ a → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((2^a + 1) * U) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a * c) →
      ((2^a + 1) * U) * (∏ p ∈ S, (p+1)) = (2 * (2^a * c)) * (∏ p ∈ S, p) →
      ∀ (T : Finset ℕ) (f : ℕ → ℕ), T ⊆ S →
      Set.InjOn f (T : Set ℕ) →
      (∀ p ∈ T, p % 3 = 1 ∧ p ∣ 2^a + 1 ∧
        (∀ q ∈ (p+1).primeFactors, q = 2 ∨ q % 3 = 1) ∧
        f p ∈ S ∧ f p ∣ p+1 ∧ f p ≠ 2) → T.card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1.H2 := by
  intro oddFactor extract bound c hc hpow hout
  obtain ⟨K, hK⟩ := bound c hc hpow hout
  refine ⟨c.primeFactorsList.length + K, ?_⟩
  intro a S ha hs hr hp E
  let R := S.filter (fun p => p % 3 = 1 ∧ p ∣ 2^a + 1 ∧
        ∀ q ∈ (p+1).primeFactors, q = 2 ∨ q % 3 = 1)
  have sub : R ⊆ S := Finset.filter_subset _ _
  have hdiv : (∏ p ∈ R, (p+1)) ∣ (2^(a+1) * c) * (∏ p ∈ S, p) := by
    rw [show 2^(a+1) * c = 2 * (2^a * c) by rw [pow_succ]; ring, ← E]
    exact (Finset.prod_dvd_prod_of_subset R S (fun p => p+1) sub).trans (dvd_mul_left _ _)
  have hc0 : c ≠ 0 := by obtain ⟨t, ht⟩ := hc; omega
  obtain ⟨T, hT, f, hinj, hf, hcard⟩ :=
    extract c (a+1) S R hc0 sub (fun p h => (hp p h).1) hdiv (by
      intro p h
      obtain ⟨hS, hx, hy, _⟩ := Finset.mem_filter.mp h
      exact oddFactor p a (hp p hS).1 hx hy)
  have hbound := hK a S ha hs hr hp E T f (hT.trans sub) hinj (by
    intro p h
    obtain ⟨_, hx, hy, hz⟩ := Finset.mem_filter.mp (hT h)
    exact ⟨hx, hy, hz, hf p h⟩)
  exact hcard.trans (Nat.add_le_add_left hbound _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1_H2_R2
