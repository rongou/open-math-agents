import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R2_H2_R2

-- Bound the two-adic exponent at each fixed bound on the number of prime factors.
def H1 : Prop :=
  ∀ k : ℕ, ∃ A : ℕ, ∀ m r : ℕ,
    m.primeFactors.card ≤ k → r.Prime → m.Coprime r →
    (r + 1) * (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) = 2 * m * r →
    padicValNat 2 m ≤ A

-- Only boundedly many distinct prime factors can occur in a cofactor
-- admitting a completing prime at least twice its two-adic exponent.
def H2 : Prop :=
  ∃ k : ℕ, ∀ m r : ℕ, r.Prime → 5 ≤ r → m.Coprime r →
    (r + 1) * (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) = 2 * m * r →
    2 * padicValNat 2 m ≤ r → m.primeFactors.card ≤ k

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R2.H2 := by
  rintro hfixed ⟨k, hcount⟩
  obtain ⟨A, hA⟩ := hfixed k
  refine ⟨A, ?_⟩
  intro m
  let s := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
  let d := 2 * m - s
  let r := s / d
  change A < padicValNat 2 m → 0 < d → d ∣ s → r.Prime → 5 ≤ r →
    m.Coprime r → m ≤ padicValNat 2 m * d
  intro ha hd hdiv hr h5 hc
  have hs : r * d = s := Nat.div_mul_cancel hdiv
  have hsum : d + s = 2 * m := by dsimp [d] at hd ⊢; omega
  have heq : (r + 1) * s = 2 * m * r := by
    rw [← hsum, add_mul, add_mul, one_mul, Nat.mul_comm d r, hs, Nat.mul_comm s r]
    omega
  by_contra! h
  have hlarge : 2 * padicValNat 2 m ≤ r := by
    by_contra! hsmall
    have hprod := Nat.mul_le_mul_right d (show r + 1 ≤ 2 * padicValNat 2 m by omega)
    nlinarith
  exact (Nat.not_le_of_gt ha) (hA m r (hcount m r hr h5 hc heq hlarge) hr hc heq)

end OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R2_H2_R2
