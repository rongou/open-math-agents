import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2

/-! Finiteness for bounded residual supports and the cardinality bound at core 3^13. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H1_R1

/- With bounded support size, a sequence of supports has a subsequence
on which each ordered prime is constant or tends to infinity. The latter
factors tend to one. The surviving product has odd denominator, whereas
A / B in lowest terms has even denominator. -/
def H1 : Prop :=
  ∀ A B k : ℕ, Odd A → Even B → 0 < B →
    {a : ℕ | ∃ P : Finset ℕ, P.card ≤ k ∧ (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      (2^a+1)*B*(∏ p ∈ P, (p+1)) = 2^a*A*(∏ p ∈ P, p)}.Finite

/- Bound the number of unforced primes in the residual balance at 3^13.
The odd-part identity records which primes can divide shifted primes. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 269 ≤ a →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) →
    (2^a+1)*(∏ p ∈ P, ordCompl[2](p+1)) = 19683*(∏ p ∈ P, p) →
    (2^a+1)*16384*(∏ p ∈ P, (p+1)) = 2^a*19683*(∏ p ∈ P, p) →
    P.card ≤ k

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2.H1 := by
  intro finite_support bound
  obtain ⟨k, hk⟩ := bound
  apply (finite_support 19683 16384 k (by decide) (by decide) (by decide)).subset
  intro a ha
  obtain ⟨⟨prime, lower⟩, _, S, _, _, primes, balance⟩ := ha
  obtain ⟨P, _, good, full, oddPart, _⟩ :=
    Core1594323Seed.of_test (by omega : 0 < a) primes balance
  rw [pow_succ (2 : ℕ) a] at full
  have eq : (2^a+1)*16384*(∏ p ∈ P, (p+1)) = 2^a*19683*(∏ p ∈ P, p) := by
    nlinarith only [full]
  exact ⟨P, hk a P prime lower good oddPart eq, fun p hp => ⟨(good p hp).1, (good p hp).2.1⟩, eq⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H1_R1
