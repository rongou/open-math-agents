import OMAReductions.R_oeis_a394500_R1_H2_R1

-- Reduction oeis-a394500.R1.H2.R1.H2.R1 of step oeis-a394500.R1.H2.R1.H2
-- Credit: @AaronChapman

/-!
Three finite bands of the open step, each a finite witness check (primality by trial division),
and the open rest.
-/

namespace OMA.R_oeis_a394500_R1_H2_R1_H2_R1

/-- The band `450 < n ≤ 5000`: a finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 5000 → 24 < n → ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n

/-- The band `5000 < n ≤ 10000`: a finite check. -/
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n → n ≤ 10000 → 24 < n → ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n

/-- The band `10000 < n ≤ 15000`: a finite check. -/
def H3 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≤ 15000 → 24 < n → ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n

/-- The open rest: every `n > 15000`. -/
def H4 : Prop :=
  ∀ n : ℕ, 15000 < n → 24 < n → ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a394500_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n h0 hq0
  by_cases c1 : n ≤ 5000
  · exact h1 n h0 c1 hq0
  by_cases c2 : n ≤ 10000
  · exact h2 n (by omega) c2 hq0
  by_cases c3 : n ≤ 15000
  · exact h3 n (by omega) c3 hq0
  exact h4 n (by omega) hq0

end OMA.R_oeis_a394500_R1_H2_R1_H2_R1
