import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R2_H2_R1

-- At the first exponent giving minus one modulo q, either the square
-- is already present or the remaining odd multiplier supplies q.
def H1 : Prop :=
  ∀ p e q : ℕ, q.Prime → 2 < q → q ^ 2 ∣ 1 + p ^ e →
    ∃ d k : ℕ, e = d * k ∧ Odd k ∧ q ∣ 1 + p ^ d ∧
      (∀ j < d, ¬ q ∣ 1 + p ^ j) ∧ (q ∣ k ∨ q ^ 2 ∣ 1 + p ^ d)

-- Exponent lifting forces a shorter prime-power component.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    ∀ q : ℕ, q.Prime → q ∣ n → Even (n.factorization q) →
    ∀ p ∈ n.primeFactors, ∀ t : ℕ, n.factorization p = t * q →
      q ∣ 1 + p ^ t → q ≤ 2 * padicValNat 2 n

-- Bound the primes for which the first minus-one exponent already lifts.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    ∀ q : ℕ, q.Prime → q ∣ n → Even (n.factorization q) →
    ∀ p ∈ n.primeFactors, ∀ d : ℕ, d ∣ n.factorization p →
      (∀ j < d, ¬ q ∣ 1 + p ^ j) → q ^ 2 ∣ 1 + p ^ d →
      q ≤ 2 * padicValNat 2 n

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R2.H2 := by
  rintro h ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  rintro n hn ha q hq hqn he ⟨p, hp, hs⟩
  by_cases hsmall : q ≤ 2
  · omega
  obtain ⟨d, k, hek, hk, hd, hmin, hl | hs'⟩ :=
    h p _ q hq (by omega) hs
  · obtain ⟨b, hb⟩ := hl
    have hbodd : Odd b := (Nat.odd_mul.mp (hb ▸ hk)).2
    apply hA n hn (lt_of_le_of_lt (le_max_left _ _) ha) q hq hqn he p hp (d * b)
    · rw [hek, hb]
      ring
    · rw [pow_mul, Nat.add_comm]
      exact dvd_trans (by simpa [Nat.add_comm] using hd : q ∣ p ^ d + 1)
        (by simpa only [one_pow] using hbodd.nat_add_dvd_pow_add_pow (p ^ d) 1)
  · exact hB n hn (lt_of_le_of_lt (le_max_right _ _) ha) q hq hqn he p hp d
      ⟨k, hek⟩ hmin hs'

end OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R2_H2_R1
