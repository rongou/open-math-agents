import OMAReductions.R_oeis_a247790_R1

-- Reduction oeis-a247790.R1.H1.R1 of step oeis-a247790.R1.H1
-- Credit: @EN1AK

namespace OMA.R_oeis_a247790_R1_H1_R1

/-- Primality of `(t ^ a + 1) / 2` forces the exponent to be a power of two. -/
def H1 : Prop := ∀ p t a : ℕ, p.Prime → t.Prime → Odd t → 0 < a →
    2 * p - 1 = t ^ a → ∃ k, a = 2 ^ k

/-- The exceptional even-exponent prime-power repunit with power-of-two exponent. -/
def H2 : Prop := ∀ t a r e : ℕ, t.Prime → Odd t → 0 < a → Even a →
    (∃ k, a = 2 ^ k) → r.Prime → Odd r → Even e →
    ArithmeticFunction.sigma 1 (t ^ a) = r ^ e → t = 3 ∧ a = 4 ∧ r = 11 ∧ e = 2

theorem main : H1 → H2 → OMA.R_oeis_a247790_R1.H1 := by
  intro hpow hclass p t a r e hp ht hto ha hae hr hro he hpt hsigma
  obtain ⟨k, hk⟩ := hpow p t a hp ht hto ha hpt
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hclass t a r e ht hto ha hae ⟨k, hk⟩ hr hro he hsigma
  change ¬ (ArithmeticFunction.sigma 1 (11 ^ 2)).Prime
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
  norm_num [Finset.sum_range_succ]

end OMA.R_oeis_a247790_R1_H1_R1
