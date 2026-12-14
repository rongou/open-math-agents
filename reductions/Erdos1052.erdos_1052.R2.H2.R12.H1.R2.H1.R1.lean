import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R2_H1_R1

-- Each shifted prime divisible by three consumes one factor of three.
-- The squarefree product can supply at most one beyond those in c.
def H1 : Prop :=
  ∀ (c a : ℕ) (S : Finset ℕ), 0 < c → (∀ p ∈ S, p.Prime) →
    (∏ p ∈ S, (1+p)) ∣ (2 * (2^a*c)) * ∏ p ∈ S, p →
    (S.filter fun p => 3 ∣ 1+p).card ≤ c.factorization 3 + 1

-- Bound the primes in the residue class one, which escape that valuation.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M : ℕ, ∀ (a : ℕ) (S : Finset ℕ), Even a → 5 ≤ a →
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u * (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p →
      (S.filter fun p => p % 3 = 1).card ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R2.H1 := by
  intro valuation sparse c odd powerful
  obtain ⟨M, bound⟩ := sparse c odd powerful
  refine ⟨M + c.factorization 3 + 2, ?_⟩
  intro a S even large b u card range primes balance
  have one := bound a S even large card range primes balance
  have two := valuation c a S odd.pos (fun p hp => (primes p hp).1)
    (by rw [← balance]; exact dvd_mul_left _ _)
  let A := S.filter fun p => p % 3 = 1
  let B := S.filter fun p => 3 ∣ 1+p
  have cover : S ⊆ insert 3 (A ∪ B) := by
    intro p hp
    by_cases h : 3 ∣ p
    · have eq := (Nat.dvd_prime (primes p hp).1).mp h
      simp_all
    · simp only [Finset.mem_insert, Finset.mem_union, A, B, Finset.mem_filter, hp, true_and]
      omega
  have total := Finset.card_le_card cover
  have ins := Finset.card_insert_le 3 (A ∪ B)
  have union := Finset.card_union_le A B
  change A.card ≤ M at one
  change B.card ≤ _ at two
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R2_H1_R1
