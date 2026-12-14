import Mathlib

/-!
# Global scaling of a lattice with a displacement field
Source: https://mathoverflow.net/questions/181765
Represent the reference sites by a set L. Under a uniform dilation of the entire
configuration, each scaled reference site must move to the scaled position of
its original displaced site. This determines the new field on the scaled sites.
-/

namespace OMA.S_mo_181765

theorem main : ∀ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : Set E) (w : E → E) (a : ℝ), a ≠ 0 → ∀ v : E → E,
    (∀ x ∈ L, a • x + v (a • x) = a • (x + w x)) ↔
    (∀ y ∈ (fun x : E => a • x) '' L, v y = a • w (a⁻¹ • y)) := by
  sorry

end OMA.S_mo_181765
