import OMAReductions.R_OeisA218656_conjecture_4_R1_H1_R1

/-!
# The inputs from 100000 to 499999, cut by size

Every input needs its own primality certificate (a few hundred bytes of certificate
text), so the inputs of the step `OeisA218656.conjecture_4.R1.H1.R1.H4` are cut into 4 consecutive intervals,
each again a finite check. `main` is the case split.
-/

namespace OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1

/-- The inputs from 100000 to 199999. -/
def H1 : Prop :=
  ∀ n : ℕ, 100000 ≤ n → n ≤ 199999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 200000 to 299999. -/
def H2 : Prop :=
  ∀ n : ℕ, 200000 ≤ n → n ≤ 299999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 300000 to 399999. -/
def H3 : Prop :=
  ∀ n : ℕ, 300000 ≤ n → n ≤ 399999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 400000 to 499999. -/
def H4 : Prop :=
  ∀ n : ℕ, 400000 ≤ n → n ≤ 499999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA218656_conjecture_4_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 n hlo hhi
  by_cases c1 : n ≤ 199999
  · exact h1 n hlo c1
  ·
    by_cases c2 : n ≤ 299999
    · exact h2 n (by omega) c2
    ·
      by_cases c3 : n ≤ 399999
      · exact h3 n (by omega) c3
      ·
        exact h4 n (by omega) hhi

end OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H4_R1
