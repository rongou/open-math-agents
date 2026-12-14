import OMAStatements.S_oeis_a267780

namespace OMA.R_oeis_a267780_R1

open OMA.S_oeis_a267780
open PowerSeries

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 3 < n → (a n : ℤ) = 4 * a (n - 1) + a (n - 2) - 4 * a (n - 3))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 4 * X)) = (1 + X + 4 * X ^ 2 + 24 * X ^ 3 : PowerSeries ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a267780.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a267780_R1
