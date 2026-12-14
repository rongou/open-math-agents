import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H2_R1

/- With bounded cardinality, an unbounded sequence of exponents would
give a limiting product over the primes that stabilize. Its denominator
is odd, whereas the limiting required gain has denominator 2^20. -/
def H1 : Prop :=
  ∀ N : ℕ, {a : ℕ | ∃ P : Finset ℕ, P.card ≤ N ∧
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
    (2^a+1)*2^21*(∏ p ∈ P, (p+1)) = 2^(a+1)*1565001*(∏ p ∈ P, p)}.Finite

/- Bound the number of residual primes after removing the forced block
for exponents of the form 2^k at height at least fourteen. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ k : ℕ, 14 ≤ k → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 139 ∧
      p ∉ ({5,19,23,137,151,547,4831,9661} : Finset ℕ)) →
    (2^(2^k)+1)*2^21*(∏ p ∈ P, (p+1)) =
      2^(2^k+1)*1565001*(∏ p ∈ P, p) → P.card ≤ N

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3.H2 := by
  intro finite ⟨N,bound⟩
  apply (finite N).subset
  intro a hw
  obtain ⟨⟨hk,ha⟩,lo,S,_,_,hs,E⟩ := hw
  have pos : 0 < a := by omega
  obtain ⟨hp,hout,eq⟩ := Core42255027.balance_of_test pos hs E
  have pr (p : ℕ) (h : p ∈ S) : p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 139 := by
    have out := hout p h
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at out
    exact ⟨(hp p h).1,(hp p h).2,out⟩
  obtain ⟨_,_,hr,bal,_,_⟩ := Core3139Seed.residual pos pr eq
  exact ⟨_,bound _ hk _ hr (ha ▸ bal),fun p h => ⟨(hr p h).1,(hr p h).2.1⟩,bal⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H2_R1
