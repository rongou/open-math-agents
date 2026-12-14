import OMAStatements.S_oeis_a224666

namespace OMA.R_oeis_a224666_R1

open OMA.S_oeis_a224666

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (PowerSeries.mk fun n => (a n : ℚ)) * (1 - PowerSeries.X) ^ 3 = 2 * PowerSeries.X * (39 - 63 * PowerSeries.X + 26 * PowerSeries.X ^ 2)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → (a n : ℤ) = 3 * (a (n - 1) : ℤ) - 3 * (a (n - 2) : ℤ) + (a (n - 3) : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a224666.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a224666_R1
