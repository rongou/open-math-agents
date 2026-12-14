import OMAStatements.S_oeis_a373516

namespace OMA.R_oeis_a373516_R1

open OMA.S_oeis_a373516

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  a 12 < a 11

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 11 < n → a n ≤ a (n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373516.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a373516_R1
