import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H2_R2

/-! A bound on the number of terminal primes and a bound on divisibility-chain
length together control the number of primes in an admissible set. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H2_R2_H1_R1

-- Count the terminal primes in the descending divisibility graph.
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → ¬ r ^ 2 ∣ σ) →
    ∃ K : ℕ, ∀ a : ℕ, 5 ≤ a → Nat.Coprime c (2 ^ a + 1) → Squarefree (2 ^ a + 1) →
      ∀ S : Finset ℕ, 4 ≤ S.card →
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c) →
        (2 ^ a + 1).primeFactors ⊆ S →
        (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → r ∣ σ → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) →
        σ.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
        c ∣ σ * ∏ p ∈ S, (1 + p) →
        (2 ^ a + 1) * σ * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * c * ∏ p ∈ S, p →
        (S.filter fun p => ∀ r ∈ S, ¬ r ∣ 1 + p).card ≤ K

-- Bound the height of the graph, reading each path from small to large.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → ¬ r ^ 2 ∣ σ) →
    ∃ K : ℕ, ∀ a : ℕ, 5 ≤ a → Nat.Coprime c (2 ^ a + 1) → Squarefree (2 ^ a + 1) →
      ∀ S : Finset ℕ, 4 ≤ S.card →
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c) →
        (2 ^ a + 1).primeFactors ⊆ S →
        (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c → r ∣ σ → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) →
        σ.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
        c ∣ σ * ∏ p ∈ S, (1 + p) →
        (2 ^ a + 1) * σ * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * c * ∏ p ∈ S, p →
        ∀ (n : ℕ) (f : Fin n → ℕ), StrictMono f → (∀ i, f i ∈ S) →
        (∀ i j : Fin n, j.val = i.val + 1 → f i ∣ 1 + f j) → n ≤ K

-- Each odd non-core prime occurs at most once on the right, so it divides
-- at most one shifted prime. Following larger neighbours from each terminal
-- gives paths covering S, with at most D vertices per terminal.
def H3 : Prop :=
  ∀ (S : Finset ℕ) (c k L D : ℕ), c ≠ 0 →
    (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ c) →
    (∏ p ∈ S, (1 + p)) ∣ 2 ^ k * c * ∏ p ∈ S, p →
    (S.filter fun p => ∀ r ∈ S, ¬ r ∣ 1 + p).card ≤ L →
    (∀ (n : ℕ) (f : Fin n → ℕ), StrictMono f → (∀ i, f i ∈ S) →
        (∀ i j : Fin n, j.val = i.val + 1 → f i ∣ 1 + f j) → n ≤ D) →
    S.card ≤ L * D

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H2_R2.H1 := by
  intro leaves depth cover c hc hp hn σ hsq
  obtain ⟨L, hL⟩ := leaves c hc hp hn hsq
  obtain ⟨D, hD⟩ := depth c hc hp hn hsq
  refine ⟨L * D, ?_⟩
  intro a ha hcop hsf S hcard hpr hsub hforce hval hdvd heq
  have hc0 : c ≠ 0 := by
    obtain ⟨m, hm⟩ := hc
    omega
  apply cover S c (a + 1) L D hc0 hpr
  · rw [← heq]
    exact dvd_mul_left _ _
  · exact hL a ha hcop hsf S hcard hpr hsub hforce hval hdvd heq
  · exact hD a ha hcop hsf S hcard hpr hsub hforce hval hdvd heq

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H2_R2_H1_R1
