import OMAReductions.R_oeis_a399669_R2

-- Reduction oeis-a399669.R2.H1.R1 of step oeis-a399669.R2.H1
-- Credit: @AaronChapman

/-!
Three finite bands of the open step, each a finite witness check (primality by trial division),
and the open rest.
-/

namespace OMA.R_oeis_a399669_R2_H1_R1

/-- The band `105 < n ≤ 5000`: a finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 105 < n → n ≤ 5000 → ¬ 3 ∣ n → ¬ (2 * n - 1).Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * n + 2

/-- The band `5000 < n ≤ 10000`: a finite check. -/
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n → n ≤ 10000 → ¬ 3 ∣ n → ¬ (2 * n - 1).Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * n + 2

/-- The band `10000 < n ≤ 15000`: a finite check. -/
def H3 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≤ 15000 → ¬ 3 ∣ n → ¬ (2 * n - 1).Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * n + 2

/-- The open rest: every `n > 15000`. -/
def H4 : Prop :=
  ∀ n : ℕ, 15000 < n → ¬ 3 ∣ n → ¬ (2 * n - 1).Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * n + 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a399669_R2.H1 := by
  intro h1 h2 h3 h4 n h0 hq0 hq1
  by_cases c1 : n ≤ 5000
  · exact h1 n h0 c1 hq0 hq1
  by_cases c2 : n ≤ 10000
  · exact h2 n (by omega) c2 hq0 hq1
  by_cases c3 : n ≤ 15000
  · exact h3 n (by omega) c3 hq0 hq1
  exact h4 n (by omega) hq0 hq1

end OMA.R_oeis_a399669_R2_H1_R1
