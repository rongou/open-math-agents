import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R2_H2_R1

-- At fixed support size, the unitary perfection product equation bounds
-- the two-adic exponent of the cofactor.
def H1 : Prop :=
  ∀ k : ℕ, ∃ A : ℕ, ∀ m r : ℕ, r.Prime → m.Coprime r →
    (m * r).primeFactors.card ≤ k →
    (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) * (r + 1) = 2 * m * r →
    padicValNat 2 m ≤ A

-- Exceptional simple primes can occur only on bounded prime support.
def H2 : Prop :=
  ∃ k : ℕ, ∀ m r : ℕ, r.Prime → 5 ≤ r → m.Coprime r →
    (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) * (r + 1) = 2 * m * r →
    2 * padicValNat 2 m < r + 1 → (m * r).primeFactors.card ≤ k

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R2.H2 := by
  rintro hfixed ⟨k, hsupport⟩
  obtain ⟨A, hA⟩ := hfixed k
  refine ⟨A, ?_⟩
  intro m s d r ha hd hdiv hr hf hc
  have hs : r * d = s := Nat.div_mul_cancel hdiv
  have hsum : d + s = 2 * m := by dsimp [d] at hd ⊢; omega
  have heq : s * (r + 1) = 2 * m * r := by rw [← hsum]; nlinarith
  by_contra! h
  have hlarge : 2 * padicValNat 2 m < r + 1 := by
    by_contra! hsmall
    have := Nat.mul_le_mul_right d hsmall
    nlinarith
  exact (Nat.not_le_of_lt ha) (hA m r hr hc (hsupport m r hr hf hc heq hlarge) heq)

end OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R2_H2_R1
