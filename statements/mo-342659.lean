import Mathlib
/-! # Equivalences across characteristics
https://mathoverflow.net/questions/342659

The categories of split finite étale algebras, presented by finite powers of the base field with all algebra morphisms.
-/
namespace OMA.S_mo_342659
open CategoryTheory
abbrev Powers (K : Type) [Field K] := InducedCategory (AlgCat.{0} K) (fun X : FintypeCat => AlgCat.of K (X → K))
theorem main : Nonempty (Powers ℚ ≌ Powers (ZMod 3)) := by sorry
end OMA.S_mo_342659
