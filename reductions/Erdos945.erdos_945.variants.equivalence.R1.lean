import FormalConjectures.ErdosProblems.«945»

/-!
# Reduction of the Erdős Problem 945 equivalence

`Erdos945.erdos_945.variants.equivalence` states that the big-O form `Erdos945Prop` and the
constant form `Erdos945Constant` of the problem are equivalent. Each direction of an equivalence
between two formulations is a separate argument: one goes from a bound with a slowly varying
function to a uniform constant, the other extracts the bound from the constant. Neither direction
implies the other.
-/

namespace OMA.R_Erdos945_erdos_945_variants_equivalence_R1

open Erdos945

/-- The big-O form gives the constant form. -/
def H1 : Prop := Erdos945Prop → Erdos945Constant

/-- The constant form gives the big-O form. -/
def H2 : Prop := Erdos945Constant → Erdos945Prop

theorem main : H1 → H2 → type_of% @Erdos945.erdos_945.variants.equivalence := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_Erdos945_erdos_945_variants_equivalence_R1
