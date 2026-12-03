import Mathlib

/-!
# The space of nonunital ring homomorphisms to the two-element field

Source: https://mathoverflow.net/questions/433010
Credit: @marcusbuffett
-/

namespace OMA.S_mo_433010

/-- In the pointwise topology all such homomorphisms, including zero,
form a compact closed subspace of a product of discrete two-point spaces.
Each character is uniquely determined by its kernel, with the whole ring
serving as the kernel of the zero character. -/
theorem main :
    ∀ {A : Type*} [NonUnitalCommRing A],
      let chars : Set (A → ZMod 2) := Set.range (fun f : A →ₙ+* ZMod 2 => (f : A → ZMod 2))
      IsClosed chars ∧ IsCompact chars ∧
        Function.Injective (fun f : A →ₙ+* ZMod 2 => {a : A | f a = 0}) := by
  sorry

end OMA.S_mo_433010
