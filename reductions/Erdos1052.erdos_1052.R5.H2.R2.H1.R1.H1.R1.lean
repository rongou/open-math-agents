import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1

/-! Reduction to the least exponent giving minus one modulo the selected prime. -/

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H1_R1

/-- Descend to the first exponent giving minus one modulo q.
The quotient of the exponents is odd and smaller than q, so lifting
the exponent preserves the valuation. -/
def H1 : Prop :=
  ∀ a q : ℕ, q.Prime → 0 < a → 2 * a < q → q ∣ 1 + 2 ^ a →
    ∃ d : ℕ, d ∣ a ∧ q ∣ 1 + 2 ^ d ∧ (∀ j < d, ¬ q ∣ 1 + 2 ^ j) ∧
      (1 + 2 ^ a).factorization q = (1 + 2 ^ d).factorization q ∧ Odd (a / d)

/-- A large primitive prime occurring oddly at a divisor of the exponent
at two cannot be the last odd-exponent component once that exponent is
large enough. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n d q : ℕ, Erdos1052.IsUnitaryPerfect n → A < n.factorization 2 →
    d ∣ n.factorization 2 → Odd (n.factorization 2 / d) →
    2 * n.factorization 2 < q → q ∈ n.primeFactors → Odd (n.factorization q) →
    (∀ j < d, ¬ q ∣ 1 + 2 ^ j) → Odd ((1 + 2 ^ d).factorization q) →
    ∃ p ∈ n.primeFactors, q < p ∧ Odd (n.factorization p)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1.H1 := by
  rintro h ⟨A, hA⟩
  refine ⟨A, ?_⟩
  intro n q hn ha hq ho hlarge hmax
  rw [← Nat.factorization_def n Nat.prime_two] at ha hlarge
  by_contra he
  have hodd := Nat.not_even_iff_odd.mp he
  have hdvd : q ∣ 1 + 2 ^ n.factorization 2 := by
    by_contra hnot
    rw [Nat.factorization_eq_zero_of_not_dvd hnot] at he
    exact he (by simp)
  obtain ⟨d, hd, hdiv, hfirst, hv, hquot⟩ :=
    h _ _ (Nat.prime_of_mem_primeFactors hq) (by omega) hlarge hdvd
  obtain ⟨p, hp, hlt, hpo⟩ := hA n d q hn ha hd hquot hlarge hq ho hfirst (hv ▸ hodd)
  exact (hmax p hp hpo).not_gt hlt

end OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H1_R1
