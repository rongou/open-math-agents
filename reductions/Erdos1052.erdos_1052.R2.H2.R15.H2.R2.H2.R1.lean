import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R2_H2_R1

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ N : ℕ, ∀ k : ℕ, Odd k → 5 ≤ 2*k →
      let b := 2^(2*k)*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
        S.card ≤ N

def H2 : Prop :=
  ∀ c N : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ k : ℕ, Odd k → 5 ≤ 2*k →
      let b := 2^(2*k)*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
        S.card ≤ N → k ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R2.H2 := by
  intro cardBound sizeBound c oc hc
  obtain ⟨N, hN⟩ := cardBound c oc hc
  obtain ⟨B, hB⟩ := sizeBound c N oc hc
  refine ⟨B, ?_⟩
  intro k ok hk b u S hs hi hp he p hpk
  exact (Nat.le_of_dvd ok.pos (Nat.dvd_of_mem_primeFactors hpk)).trans
    (hB k ok hk S hs hi hp he (hN k ok hk S hs hi hp he))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H2_R2_H2_R1
