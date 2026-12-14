import OMAReductions.R_oeis_a234451_R1_H2_R1

-- Reduction oeis-a234451.R1.H2.R1.H4.R1 of step oeis-a234451.R1.H2.R1.H4
-- Credit: @AaronChapman

/-!
Soft split of the open tail `n > 15000` into finite witness bands (OEIS checked
through `50000`) and the remaining conjecture.
-/

namespace OMA.R_oeis_a234451_R1_H2_R1_H4_R1

/-- Finite band `15000 < n ≤ 25000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 15000 < n → n ≤ 25000 →
    ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e + 3).Prime

/-- Finite band `25000 < n ≤ 50000` (OEIS verification range). -/
def H2 : Prop :=
  ∀ n : ℕ, 25000 < n → n ≤ 50000 →
    ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e + 3).Prime

/-- Open rest: every `n > 50000`. -/
def H3 : Prop :=
  ∀ n : ℕ, 50000 < n →
    ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
      3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e + 3).Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a234451_R1_H2_R1.H4 := by
  intro h1 h2 h3 n hn
  by_cases c1 : n ≤ 25000
  · exact h1 n hn c1
  by_cases c2 : n ≤ 50000
  · exact h2 n (by omega) c2
  exact h3 n (by omega)

end OMA.R_oeis_a234451_R1_H2_R1_H4_R1