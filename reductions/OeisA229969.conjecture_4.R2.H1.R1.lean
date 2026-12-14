import OMAReductions.R_OeisA229969_conjecture_4_R2

-- Reduction OeisA229969.conjecture_4.R2.H1.R1 of step OeisA229969.conjecture_4.R2.H1
-- Credit: @AaronChapman

/-!
Three finite bands of the open step, each a finite witness check (primality by trial division),
and the open rest.
-/

namespace OMA.R_OeisA229969_conjecture_4_R2_H1_R1

/-- The band `318 < n ≤ 800`: a finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 318 < n → n ≤ 800 → n % 5 ≠ 3 → ∃ y : ℕ, 0 < y ∧ y < n - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (n - 3 - y) - 1).Prime ∧ (6 * y * (n - 3 - y) + 1).Prime

/-- The band `800 < n ≤ 1300`: a finite check. -/
def H2 : Prop :=
  ∀ n : ℕ, 800 < n → n ≤ 1300 → n % 5 ≠ 3 → ∃ y : ℕ, 0 < y ∧ y < n - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (n - 3 - y) - 1).Prime ∧ (6 * y * (n - 3 - y) + 1).Prime

/-- The band `1300 < n ≤ 1800`: a finite check. -/
def H3 : Prop :=
  ∀ n : ℕ, 1300 < n → n ≤ 1800 → n % 5 ≠ 3 → ∃ y : ℕ, 0 < y ∧ y < n - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (n - 3 - y) - 1).Prime ∧ (6 * y * (n - 3 - y) + 1).Prime

/-- The open rest: every `n > 1800`. -/
def H4 : Prop :=
  ∀ n : ℕ, 1800 < n → n % 5 ≠ 3 → ∃ y : ℕ, 0 < y ∧ y < n - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (n - 3 - y) - 1).Prime ∧ (6 * y * (n - 3 - y) + 1).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA229969_conjecture_4_R2.H1 := by
  intro h1 h2 h3 h4 n h0 hq0
  by_cases c1 : n ≤ 800
  · exact h1 n h0 c1 hq0
  by_cases c2 : n ≤ 1300
  · exact h2 n (by omega) c2 hq0
  by_cases c3 : n ≤ 1800
  · exact h3 n (by omega) c3 hq0
  exact h4 n (by omega) hq0

end OMA.R_OeisA229969_conjecture_4_R2_H1_R1

-- CI cleanup: check-proof retrigger (2026-12-11T00:24Z)
