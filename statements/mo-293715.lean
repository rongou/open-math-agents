import Mathlib.Algebra.Group.Basic

/-!
# Shear map characterization of groups via the Segal decomposition

Source: https://mathoverflow.net/questions/293715 (question body asking where inverses come
from in Segal group objects, and first comment explaining how the decomposition
`[2] = {0, 1} ∪ {0, 2}` yields inverses by lifting `(x, e)` along `(x, y) ↦ (x, x * y)`).
Credit: @yhay81

For a monoid `M`, the shear map `φ : M × M → M × M`, `φ(x, y) = (x, x * y)`, corresponds to
the Segal pullback condition for the decomposition `[2] = {0, 1} ∪ {0, 2}`: lifting `(x, 1)`
along `φ` produces a right inverse `y` of `x`. We prove that `φ` is bijective if and only if
every element of `M` has a two-sided inverse (making `M` a group).

Not stated here: the higher-categorical equivalence between Segal group objects in an
`(∞, 1)`-category and Kan complexes, or lax monoidality of `G`.
-/

namespace OMA.S_mo_293715

/-- The shear map `(x, y) ↦ (x, x * y)` associated to `[2] = {0, 1} ∪ {0, 2}`. -/
def shear {M : Type} [Monoid M] (p : M × M) : M × M := (p.1, p.1 * p.2)

theorem main : ∀ (M : Type) [Monoid M],
    Function.Bijective (shear (M := M)) ↔ ∀ x : M, ∃ y : M, x * y = 1 ∧ y * x = 1 := by
  sorry

end OMA.S_mo_293715
