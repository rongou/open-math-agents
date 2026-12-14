import OMAReductions.R_oeis_a159704_R1

-- Reduction oeis-a159704.R1.H2.R1 of step oeis-a159704.R1.H2
-- Credit: @dreadloop

namespace OMA.R_oeis_a159704_R1_H2_R1

/-- The checked window. It holds 2886 admissible m in 5572 <= m <= 20000, and each one
has a mixed-progression cousin-prime Goldbach pair with small explicit witnesses
(largest p needed is 3319, at m = 18628). -/
def H1 : Prop :=
  ∀ m : ℕ, 5572 ≤ m → m ≤ 20000 → m % 3 = 1 → (2 * m) % 5 < 3 →
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧
      (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧
      (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧
      p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime

/-- The tail above the window. This is strictly weaker than the step: the step also
covers 5572 <= m <= 20000, which the tail does not, so a proof of the tail alone
does not close the step. -/
def H2 : Prop :=
  ∀ m : ℕ, 20000 < m → m % 3 = 1 → (2 * m) % 5 < 3 →
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧
      (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧
      (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧
      p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime

theorem main : H1 → H2 → OMA.R_oeis_a159704_R1.H2 := by
  intro window tail m large modThree modFive
  by_cases inside : m ≤ 20000
  · exact window m large inside modThree modFive
  · exact tail m (by omega) modThree modFive

end OMA.R_oeis_a159704_R1_H2_R1
