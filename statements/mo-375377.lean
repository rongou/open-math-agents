import Mathlib

/-! # Why admissible representations?
https://mathoverflow.net/questions/375377

For the trivial group all vectors and all dual vectors are smooth, and admissibility means finite dimensionality. The canonical map to the double smooth contragredient is onto for admissible representations of this group, but not for a countable direct sum of trivial characters.
-/
namespace OMA.S_mo_375377

theorem main :
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Function.Surjective (Module.Dual.eval ℂ V)) ∧
    ¬ Function.Surjective (Module.Dual.eval ℂ (ℕ →₀ ℂ)) := by sorry

end OMA.S_mo_375377
