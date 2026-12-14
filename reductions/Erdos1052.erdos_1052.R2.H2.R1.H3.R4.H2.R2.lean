import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R4.H2.R2 of step Erdos1052.erdos_1052.R2.H2.R1.H3.R4.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H2_R2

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
        (2 ^ a + 1) * σ * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * c * ∏ p ∈ S, p → S.card ≤ K

def H2 : Prop :=
  ∀ c σ K : ℕ, 0 < σ →
    {a : ℕ | ∃ S : Finset ℕ, S.card ≤ K ∧ (∀ p ∈ S, 0 < p) ∧
      (2 ^ a + 1) * σ * ∏ p ∈ S, (1 + p) =
        2 ^ (a + 1) * c * ∏ p ∈ S, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4.H2 := by
  intro hbound hfinite c hc hp hn
  intro σ hsq
  obtain ⟨K, hK⟩ := hbound c hc hp hn hsq
  have hpos : 0 < σ := Finset.prod_pos fun q _ => by positivity
  apply (hfinite c σ K hpos).subset
  intro a ha
  obtain ⟨h5, hcop, hsf, S, hcard, hpr, hsub, hforce, hval, hdvd, heq⟩ := ha
  exact ⟨S, hK a h5 hcop hsf S hcard hpr hsub hforce hval hdvd heq,
    fun p h => (hpr p h).1.pos, heq⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H2_R2
