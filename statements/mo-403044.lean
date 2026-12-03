import Mathlib

/-!
# Decomposing an augmentation ideal over the base ring and group ring

Source: https://mathoverflow.net/questions/403044
Credit: @marcusbuffett
-/

namespace OMA.S_mo_403044

/-- In coefficient coordinates for the real group ring of the cyclic group
of order three, the augmentation ideal has a basis of two vectors over ℝ.
Neither this decomposition nor any decomposition into real lines can be
invariant under the group ring action: the cyclic shift preserves no line
in the augmentation ideal. -/
theorem main :
    let V : Set (ℝ × ℝ × ℝ) := {v | v.1 + v.2.1 + v.2.2 = 0}
    (∀ v ∈ V, ∃! ab : ℝ × ℝ, v = (ab.1, ab.2, -ab.1 - ab.2)) ∧
    (∀ v ∈ V, v ≠ 0 → ∀ l : ℝ, (v.2.2, v.1, v.2.1) ≠ l • v) := by
  sorry

end OMA.S_mo_403044
