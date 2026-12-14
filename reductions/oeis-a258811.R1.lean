import OMAStatements.S_oeis_a258811

/-!
Split the bounded twin-prime multiple conjecture and rational twin-prime ratio conjecture in OEIS A258811 into H1 and H2.
-/

namespace OMA.R_oeis_a258811_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧
    q + 1 = n * (p + 1) ∧ p + n ≤ n ^ 2 + 5

def H2 : Prop :=
  ∀ r : ℚ, 0 < r → ∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧
    r = ((p + 1 : ℕ) : ℚ) / ((q + 1 : ℕ) : ℚ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a258811.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a258811_R1
