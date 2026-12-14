import Mathlib

/-! # Is the collage of two spatial toposes a spatial topos?
https://mathoverflow.net/questions/157728

Counterexample: both layers are sets (sheaves on a point, up to equivalence).
The terminal-profunctor collage is their categorical join. It fails even the
necessary condition of having a subobject classifier.
-/
namespace OMA.S_mo_157728
open CategoryTheory
theorem main : ¬ HasSubobjectClassifier (Join Type Type) := by sorry
end OMA.S_mo_157728
