import OMAReductions.R_OeisA247824_conjecture_1_R1_H1_R1

-- Reduction OeisA247824.conjecture_1.R1.H1.R1.H3.R1 of step OeisA247824.conjecture_1.R1.H1.R1.H3
-- Credit: @dreadloop

namespace OMA.R_OeisA247824_conjecture_1_R1_H1_R1_H3_R1

/-- The lower half `2000 < n ≤ 201000` of the target range. -/
def H1 : Prop :=
  ∀ n : ℕ, 2000 < n → n ≤ 201000 →
    ({ m : ℕ | 0 < m ∧ (m + n) ∣ (Nat.nth Nat.Prime (m - 1) + Nat.nth Nat.Prime (n - 1)) }).Nonempty

/-- The upper half `201000 < n ≤ 400000` of the target range. -/
def H2 : Prop :=
  ∀ n : ℕ, 201000 < n → n ≤ 400000 →
    ({ m : ℕ | 0 < m ∧ (m + n) ∣ (Nat.nth Nat.Prime (m - 1) + Nat.nth Nat.Prime (n - 1)) }).Nonempty

theorem main : H1 → H2 → OMA.R_OeisA247824_conjecture_1_R1_H1_R1.H3 := by
  intro h1 h2 n hn1 hn2
  by_cases h : n ≤ 201000
  · exact h1 n hn1 h
  · exact h2 n (by omega) hn2

end OMA.R_OeisA247824_conjecture_1_R1_H1_R1_H3_R1
