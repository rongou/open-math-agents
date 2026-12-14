import OMAReductions.R_OeisA218656_conjecture_4_R1_H1_R1

/-!
# The inputs from 8000 to 99999, cut by size

Every input needs its own primality certificate (a few hundred bytes of certificate
text), so the inputs of the step `OeisA218656.conjecture_4.R1.H1.R1.H3` are cut into 4 consecutive intervals,
each again a finite check. `main` is the case split.
-/

namespace OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H3_R1

/-- The inputs from 8000 to 19999. -/
def H1 : Prop :=
  ∀ n : ℕ, 8000 ≤ n → n ≤ 19999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 20000 to 39999. -/
def H2 : Prop :=
  ∀ n : ℕ, 20000 ≤ n → n ≤ 39999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 40000 to 69999. -/
def H3 : Prop :=
  ∀ n : ℕ, 40000 ≤ n → n ≤ 69999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

/-- The inputs from 70000 to 99999. -/
def H4 : Prop :=
  ∀ n : ℕ, 70000 ≤ n → n ≤ 99999 →
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 16 + (2 * n + 1 - x) ^ 16)

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA218656_conjecture_4_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 n hlo hhi
  by_cases c1 : n ≤ 19999
  · exact h1 n hlo c1
  ·
    by_cases c2 : n ≤ 39999
    · exact h2 n (by omega) c2
    ·
      by_cases c3 : n ≤ 69999
      · exact h3 n (by omega) c3
      ·
        exact h4 n (by omega) hhi

end OMA.R_OeisA218656_conjecture_4_R1_H1_R1_H3_R1
