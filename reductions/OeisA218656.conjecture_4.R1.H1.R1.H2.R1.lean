import OMAReductions.R_OeisA218656_conjecture_4_R1_H1_R1

/-!
# The inputs from 2000 to 7999, cut by size

Every input needs its own primality certificate for a value of 200 to 230 bits, about
250 bytes of certificate text, so the 6000 inputs of the step
`OeisA218656.conjecture_4.R1.H1.R1.H2` are cut into four intervals of 1500 inputs,
each a finite check that fits into one file. `main` is the case split.
-/

namespace OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H2_R1

/-- The inputs from 2000 to 3499. -/
def H1 : Prop :=
  ∀ n : ℕ, 2000 ≤ n → n ≤ 3499 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 3500 to 4999. -/
def H2 : Prop :=
  ∀ n : ℕ, 3500 ≤ n → n ≤ 4999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 5000 to 6499. -/
def H3 : Prop :=
  ∀ n : ℕ, 5000 ≤ n → n ≤ 6499 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 6500 to 7999. -/
def H4 : Prop :=
  ∀ n : ℕ, 6500 ≤ n → n ≤ 7999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA218656_conjecture_4_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 n hlo hhi
  by_cases a : n ≤ 3499
  · exact h1 n hlo a
  · by_cases b : n ≤ 4999
    · exact h2 n (by omega) b
    · by_cases c : n ≤ 6499
      · exact h3 n (by omega) c
      · exact h4 n (by omega) hhi

end OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H2_R1
