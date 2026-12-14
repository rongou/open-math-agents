import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R15

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H1_R3

/-- Uniform support size for the specified exponents at a fixed odd core. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, (¬ ∃ k : ℕ, Odd k ∧ a = 2*k) → 5 ≤ a →
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p → S.card ≤ K

/-- Bounded-length products of successor ratios cannot follow a strictly
increasing dyadic ratio at infinitely many exponents. -/
def H2 : Prop :=
  ∀ c D K : ℕ, 0 < c → 0 < D →
    {a : ℕ | ∃ S : Finset ℕ, S.card ≤ K ∧ (∀ p ∈ S, 0 < p) ∧
      ((2^a+1)*D)*(∏ p ∈ S, (1+p)) = (2*(2^a*c))*∏ p ∈ S, p}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R15.H1 := by
  intro support finiteRatios c odd powerful
  obtain ⟨K, bound⟩ := support c odd powerful
  let D := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  have pos : 0 < D := Finset.prod_pos fun q _ => by positivity
  apply (finiteRatios c D K odd.pos pos).subset
  intro a ha
  obtain ⟨outside, lower, S, size, interval, primes, balance⟩ := ha
  refine ⟨S, bound a outside lower S size interval primes balance,
    fun p hp => (primes p hp).1.pos, ?_⟩
  have factor := FixedCoreOddLayers.sigma_power_two_times (a := a) (by omega) odd odd.pos.ne'
  exact (congrArg (fun u : ℕ => u * ∏ p ∈ S, (1+p)) factor.symm).trans balance

end OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H1_R3
