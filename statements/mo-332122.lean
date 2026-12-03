import Mathlib

/-!
Source: https://mathoverflow.net/questions/332122
Formalization: AI-generated with Codex, submitted by @Genbox.

Interpreting the displayed periodicity literally as a simultaneous shift, the function max(x-y-1,0)² is invariant under (x,y) ↦ (x+1,y+1), vanishes on the unit square, and is nonzero elsewhere. This isolates the distinction from coordinatewise periodicity; Sobolev membership and the integral inequality are not formalized.
-/
namespace OMA.S_mo_332122

theorem main :
    let f := fun (x y : ℝ) => (max (x - y - 1) 0) ^ 2
    (∀ x y, f (x + 1) (y + 1) = f x y) ∧
    (∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → f x y = 0) ∧ f 2 0 = 1 := by sorry

end OMA.S_mo_332122