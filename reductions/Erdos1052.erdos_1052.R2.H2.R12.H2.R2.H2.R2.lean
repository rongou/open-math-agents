import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R12_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H2_R2_H2_R2

open scoped ArithmeticFunction.Omega

/-- At a fixed powerful core the odd-exponent balance uses a bounded
number of simple primes. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ k : ℕ, ∀ a : ℕ, let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      let C := ordCompl[2] (∏ q ∈ c.primeFactors, (1+q^c.factorization q))
      Odd a → a.divisors.card-1 ≤ Ω (c/c.gcd (3*C)) → 5 ≤ a →
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p∣b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p → S.card ≤ k

/-- For a fixed rational product of factors (1+1/n) and bounded
length, each denominator is bounded. Sorting the denominators bounds
the least one first, after which its factor can be removed. -/
def H2 : Prop :=
  ∀ A B k : ℕ, 0 < A → 0 < B → ∃ M : ℕ,
    ∀ x : ℕ, 0 < x → ∀ S : Finset ℕ, S.card ≤ k → (∀ p ∈ S, 0 < p) →
      (x+1)*A*(∏ p ∈ S, (1+p)) = B*x*∏ p ∈ S, p → x ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H2_R2.H2 := by
  intro support denominators c hc powerful
  obtain ⟨k, hk⟩ := support c hc powerful
  let A := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  have hA : 0 < A := Finset.prod_pos fun q _ => by positivity
  obtain ⟨M, hM⟩ := denominators A (2*c) k hA (Nat.mul_pos (by decide) hc.pos)
  refine ⟨M, ?_⟩
  intro a b u C odd count large S card interval primes balance r hr
  have sk := hk a odd count large S card interval primes balance
  have shift : u = (2^a+1)*A := FixedCoreOddLayers.sigma_power_two_times odd.pos hc hc.pos.ne'
  rw [shift] at balance
  change (2^a+1)*A*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*∏ p ∈ S, p at balance
  have bound := hM (2^a) (by positivity) S sk (fun p hp => (primes p hp).1.pos)
    (balance.trans (by ac_rfl))
  exact (Nat.le_of_dvd odd.pos (Nat.dvd_of_mem_primeFactors hr)).trans
    ((Nat.lt_two_pow_self).le.trans bound)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H2_R2_H2_R2
