import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R10.H1.R1.H3.R2 of step Erdos1052.erdos_1052.R2.H2.R10.H1.R1.H3
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H3_R3

-- With boundedly many factors, the products of (p+1)/p cannot
-- approach a fixed positive ratio strictly from below.
def H1 : Prop :=
  ∀ C D K : ℕ, 0 < C → 0 < D →
    {a : ℕ | ∃ S : Finset ℕ, S.card ≤ K ∧ (∀ p ∈ S, 0 < p) ∧
      (2^a+1)*C*(∏ p ∈ S, (p+1)) = 2^(a+1)*D*(∏ p ∈ S, p)}.Finite

-- Uniform bound on the number of auxiliary primes at the surviving heights.
def H2 : Prop :=
  ∃ K : ℕ, ∀ a : ℕ,
    let b := 2^a * (3^7 * 139^2)
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    14 ≤ a.factorization 2 → a = 2 ^ a.factorization 2 →
    a.factorization 2 ∉ ({15,16,17,18,19,21,23,30} : Finset ℕ) →
    ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p → S.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1.H3 := by
  rintro hfin ⟨K, hK⟩
  refine (hfin ((1+3^7)*(1+139^2)) (3^7*139^2) K (by decide) (by decide)).subset ?_
  rintro a ⟨hh, ha, he, S, hc, hs, hp, eqn⟩
  have hpos : 0 < a := ha ▸ Nat.pow_pos (by decide)
  obtain ⟨_, _, bal⟩ := Core42255027.balance_of_test hpos hp eqn
  exact ⟨S, hK a hh ha he S hc hs hp eqn, fun p h => (hp p h).1.pos, bal⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H3_R3
