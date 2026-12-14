import OMAStatements.S_oeis_a100311

namespace OMA.R_oeis_a100311_R1

open OMA.S_oeis_a100311

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  a 0 = 1

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, a (n + 1) = (a n * 8) ^^^ a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a100311.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a100311_R1
