import OMAStatements.S_mo_62548

namespace OMA.R_mo_62548_R1

open OMA.S_mo_62548

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  ZeroDivisorConjecture

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  SupportBound

theorem main : H1 → H2 → type_of% @OMA.S_mo_62548.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_62548_R1
