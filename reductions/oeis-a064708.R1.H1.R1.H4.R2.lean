import OMAReductions.R_oeis_a064708_R1_H1_R1

namespace OMA.R_oeis_a064708_R1_H1_R1_H4_R2

/-- The boundary point `a = b = 1` fails at offset `i = 0`. -/
def H1 : Prop :=
  ¬ ∀ i < 9, (2 ^ (1 : ℕ) * 3 ^ 1 - 5 + i).primeFactors.card = 2

/-- The remaining boundary cases, with the point `a = b = 1` removed. -/
def H2 : Prop :=
  ∀ a b : ℕ, a % 12 = 1 → b % 12 = 1 → a = 1 ∨ b = 1 →
    ¬ (a = 1 ∧ b = 1) →
    ¬ ∀ i < 9, (2 ^ a * 3 ^ b - 5 + i).primeFactors.card = 2

theorem main : H1 → H2 → OMA.R_oeis_a064708_R1_H1_R1.H4 := by
  intro hbase hrest a b ha hb hboundary hrun
  by_cases hboth : a = 1 ∧ b = 1
  · rcases hboth with ⟨rfl, rfl⟩
    exact hbase hrun
  · exact hrest a b ha hb hboundary hboth hrun

end OMA.R_oeis_a064708_R1_H1_R1_H4_R2
