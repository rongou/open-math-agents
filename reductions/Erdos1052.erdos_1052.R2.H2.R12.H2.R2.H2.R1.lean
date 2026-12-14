import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R12_H2_R2

/-! Bounding squarefree support reduces the exponent problem to a fixed-length product. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H2_R2_H2_R1

open scoped ArithmeticFunction.Omega

/-- For a fixed rational product of at most k+1 factors of the form
one plus a unit fraction, the distinguished denominator is bounded.
Indeed the smallest denominator is bounded by the product and the length.
Removing its factor gives finitely many shorter products to consider. -/
def H1 : Prop :=
  ∀ A B k : ℕ, 0 < A → ∃ N : ℕ, ∀ x : ℕ, ∀ S : Finset ℕ,
    0 < x → (∀ p ∈ S, 0 < p) → S.card ≤ k →
    (x+1)*A*(∏ p ∈ S, (1+p)) = B*x*∏ p ∈ S, p → x ≤ N

/-- Bound the number of squarefree odd primes in a balanced completion
at a fixed powerful core and with the prescribed divisor budget. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ k : ℕ, ∀ a : ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      let C := ordCompl[2] (∏ q ∈ c.primeFactors, (1+q^c.factorization q))
      Odd a → a.divisors.card-1 ≤ Ω (c/c.gcd (3*C)) → 5 ≤ a →
      ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬p∣b) →
        u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p → S.card ≤ k

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H2_R2.H2 := by
  intro denominators support c hc powerful
  obtain ⟨k, hk⟩ := support c hc powerful
  let A := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  have hA : 0 < A := Finset.prod_pos fun q _ => by positivity
  obtain ⟨N, hN⟩ := denominators A (2*c) k hA
  refine ⟨N, ?_⟩
  intro a
  dsimp only
  intro odd count large S card interval primes balance r hr
  have hcard := hk a odd count large S card interval primes balance
  have hsig := FixedCoreOddLayers.sigma_power_two_times odd.pos hc hc.pos.ne'
  dsimp only at hsig
  rw [hsig] at balance
  have hx := hN (2^a) S (by positivity) (fun p hp => (primes p hp).1.pos) hcard
    (by dsimp only [A]; convert balance using 1 <;> ring)
  exact (Nat.le_of_dvd odd.pos (Nat.dvd_of_mem_primeFactors hr)).trans
    ((Nat.lt_two_pow_self (n := a)).le.trans hx)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H2_R2_H2_R1
