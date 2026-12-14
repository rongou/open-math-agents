import Mathlib

/-!
# Separating duality for TVS?

Source: https://mathoverflow.net/questions/179214
Credit: @marcusbuffett
-/

namespace OMA.S_mo_179214

open scoped BigOperators

/-- Bourbaki's separating duality is a nondegenerate bilinear pairing.
With a Hausdorff topology on the field, separation on both sides says exactly
that both weak topologies of the dual pair are Hausdorff. -/
theorem main :
    ∀ (K E F : Type) [Field K] [AddCommGroup E] [Module K E]
      [AddCommGroup F] [Module K F] (B : E →ₗ[K] F →ₗ[K] K),
      let separates :=
        (∀ x : E, x ≠ 0 → ∃ y : F, B x y ≠ 0) ∧
        (∀ y : F, y ≠ 0 → ∃ x : E, B x y ≠ 0)
      (separates ↔ B.Nondegenerate) ∧
      (∀ [TopologicalSpace K] [T2Space K],
        separates ↔ T2Space (WeakBilin B) ∧ T2Space (WeakBilin B.flip)) := by sorry

end OMA.S_mo_179214
