import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H1_R1

/-! Truncation of the residual prime support at the square of the exponent. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H1_R1_H2_R1

/- At most a primes above a squared have total reciprocal mass at most
one over a. Along unbounded exponents their product of abundancy factors
therefore tends to one. A bounded number of remaining factors can only
have a limiting product with odd denominator. -/
def H1 : Prop :=
  ∀ A B k : ℕ, Odd A → Even B → 0 < B →
    ∃ N : ℕ, ∀ (a : ℕ) (P : Finset ℕ), P.card ≤ a →
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
      (P.filter (fun p => p ≤ a^2)).card ≤ k →
      (2^a+1)*B*(∏ p ∈ P, (p+1)) = 2^a*A*(∏ p ∈ P, p) → a ≤ N

/- Only primes below the polynomial cutoff need a uniform counting bound. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ (a : ℕ) (P : Finset ℕ), a.Prime → 269 ≤ a →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) →
    (2^a+1)*(∏ p ∈ P, ordCompl[2](p+1)) = 19683*(∏ p ∈ P, p) →
    (2^a+1)*16384*(∏ p ∈ P, (p+1)) = 2^a*19683*(∏ p ∈ P, p) →(P.filter (fun p => p ≤ a^2)).card ≤ k

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H1_R1.H2 := by
  intro gap small
  obtain ⟨k, hk⟩ := small
  obtain ⟨N, hN⟩ := gap 19683 16384 k (by decide) (by decide) (by decide)
  refine ⟨N, ?_⟩
  intro a P prime lower good oddPart full
  have hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p h => ⟨(good p h).1, (good p h).2.1⟩
  have ledger := Core1594323Seed.binary_ledger prime.pos hp (by
    rw [pow_succ (2 : ℕ) a]
    norm_num
    nlinarith only [full])
  have hcard : P.card ≤ ∑ p ∈ P, (p+1).factorization 2 := by
    calc
      P.card = ∑ _p ∈ P, 1 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p h
        have ho := (hp p h).1.odd_of_ne_two (hp p h).2
        have hd : 2 ∣ p+1 := by obtain ⟨t, ht⟩ := ho; exact ⟨t+1, by omega⟩
        exact Nat.prime_two.factorization_pos_of_dvd (by omega) hd
  have ha : P.card ≤ a := by omega
  exact ha.trans (hN a P ha hp (hk a P prime lower good oddPart full) full)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H1_R1_H2_R1
