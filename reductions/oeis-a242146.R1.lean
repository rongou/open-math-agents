import OMAStatements.S_oeis_a242146

namespace OMA.R_oeis_a242146_R1

open OMA.S_oeis_a242146
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * ((1 - X) ^ 8 : PowerSeries ℚ) = X * (74 + 521 * X + 1030 * X ^ 2 + 348 * X ^ 3 + 90 * X ^ 4 - 28 * X ^ 5 + 8 * X ^ 6 - X ^ 7))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n : ℕ, 9 ≤ n → (a n : ℚ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) + 56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242146.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a242146_R1
