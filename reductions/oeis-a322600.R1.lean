import OMAStatements.S_oeis_a322600

namespace OMA.R_oeis_a322600_R1

open OMA.S_oeis_a322600

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, productCoeff n = numerator n)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n : ℕ, 15 < n → a n = a (n-1) + a (n-2) - a (n-5) - a (n-6) - a (n-7) + a (n-8) + a (n-9) + a (n-10) - a (n-13) - a (n-14) + a (n-15))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a322600.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a322600_R1
