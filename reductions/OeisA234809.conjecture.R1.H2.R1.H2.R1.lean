import OMAReductions.R_OeisA234809_conjecture_R1_H2_R1

-- Reduction OeisA234809.conjecture.R1.H2.R1.H2.R1 of step OeisA234809.conjecture.R1.H2.R1.H2
-- Credit: @AaronChapman

/-!
Three finite bands of the open step, each a finite witness check (primality by trial division),
and the open rest.
-/

namespace OMA.R_OeisA234809_conjecture_R1_H2_R1_H2_R1

/-- The band `4000 < n ≤ 8000`: a finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 4000 < n → n ≤ 8000 → ¬ Even n → (n-2).Prime ∨ ∃ r : ℕ, r.Prime ∧ 2 < r ∧ 2*r < n ∧ (n-(r+1)).Prime ∧ (2*(r+1)+1).Prime

/-- The band `8000 < n ≤ 12000`: a finite check. -/
def H2 : Prop :=
  ∀ n : ℕ, 8000 < n → n ≤ 12000 → ¬ Even n → (n-2).Prime ∨ ∃ r : ℕ, r.Prime ∧ 2 < r ∧ 2*r < n ∧ (n-(r+1)).Prime ∧ (2*(r+1)+1).Prime

/-- The band `12000 < n ≤ 16000`: a finite check. -/
def H3 : Prop :=
  ∀ n : ℕ, 12000 < n → n ≤ 16000 → ¬ Even n → (n-2).Prime ∨ ∃ r : ℕ, r.Prime ∧ 2 < r ∧ 2*r < n ∧ (n-(r+1)).Prime ∧ (2*(r+1)+1).Prime

/-- The open rest: every `n > 16000`. -/
def H4 : Prop :=
  ∀ n : ℕ, 16000 < n → ¬ Even n → (n-2).Prime ∨ ∃ r : ℕ, r.Prime ∧ 2 < r ∧ 2*r < n ∧ (n-(r+1)).Prime ∧ (2*(r+1)+1).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA234809_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n h0 hq0
  by_cases c1 : n ≤ 8000
  · exact h1 n h0 c1 hq0
  by_cases c2 : n ≤ 12000
  · exact h2 n (by omega) c2 hq0
  by_cases c3 : n ≤ 16000
  · exact h3 n (by omega) c3 hq0
  exact h4 n (by omega) hq0

end OMA.R_OeisA234809_conjecture_R1_H2_R1_H2_R1
