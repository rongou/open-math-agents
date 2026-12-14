import OMAStatements.S_oeis_a315860

namespace OMA.R_oeis_a315860_R1

open OMA.S_oeis_a315860
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 10 - 2 * X ^ 5 + 1) = X ^ 10 + 6 * X ^ 9 + 8 * X ^ 8 + 12 * X ^ 7 + 16 * X ^ 6 + 20 * X ^ 5 + 14 * X ^ 4 + 12 * X ^ 3 + 8 * X ^ 2 + 6 * X + 1

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 < n → (a n : ℤ) = 2 * a (n - 5) - a (n - 10)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a315860.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a315860_R1
