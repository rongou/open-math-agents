import OMAStatements.S_oeis_a400792

namespace OMA.R_oeis_a400792_R1

open OMA.S_oeis_a400792

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  Function.Injective a

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  Set.range a = Set.Ioi 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a400792.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a400792_R1
