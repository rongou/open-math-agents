import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R3

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R3_H2_R1

/-- In the product for the unitary divisor sum, a prime cube is supplied
by a single component or its prime occurs in two distinct components. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q : ℕ, q.Prime → q ^ 3 ∣ n →
    (∃ p ∈ n.primeFactors, q ^ 3 ∣ 1 + p ^ n.factorization p) ∨
    (∃ p ∈ n.primeFactors, ∃ r ∈ n.primeFactors, p ≠ r ∧
      q ∣ Nat.gcd (1 + p ^ n.factorization p) (1 + r ^ n.factorization r))

/-- Bound the two-adic depth of shifted odd-multiplicity primes whose
cube divides a single shifted prime power. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, ∀ q : ℕ, q.Prime → q ≠ 2 → Odd (n.factorization q) →
    q ^ 3 ∣ 1 + p ^ n.factorization p → (1 + q).factorization 2 ≤ A

/-- Bound the same valuation for odd-multiplicity primes in the common
divisor of two distinct shifted prime powers. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, ∀ r ∈ n.primeFactors, p ≠ r →
    ∀ q : ℕ, q.Prime → q ≠ 2 → Odd (n.factorization q) →
    q ∣ Nat.gcd (1 + p ^ n.factorization p) (1 + r ^ n.factorization r) →
    (1 + q).factorization 2 ≤ C

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R3.H2 := by
  rintro splitCube ⟨A, single⟩ ⟨C, shared⟩
  refine ⟨max A C, ?_⟩
  intro n hn _ q hq hne hc ho hd
  have lower := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 1 + q ≠ 0)).mp hd
  rcases splitCube n hn q hq hc with ⟨p, hp, h⟩ | ⟨p, hp, r, hr, hpr, h⟩
  · have := single n hn p hp q hq hne ho h
    omega
  · have := shared n hn p hp r hr hpr q hq hne ho h
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R3_H2_R1
