import Mathlib

/-! Source: https://mathoverflow.net/questions/44893 -/

namespace OMA.S_mo_44893

open CategoryTheory CategoryTheory.Limits

/-- In the terminal slice of the site of types with the trivial topology, the two copies of the terminal object are covers, but their coproduct is not preserved by Yoneda. -/
theorem main : ¬ PreservesColimit (pair (PUnit : Type) (PUnit : Type)) (yoneda (C := Type)) := by sorry

end OMA.S_mo_44893
