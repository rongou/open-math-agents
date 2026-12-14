import Mathlib
/-! # Central extension of Tarski monsters
https://mathoverflow.net/questions/308539

A section-factor criterion, valid for every group and every prescribed center automorphism (in particular the stated transvection).
-/
namespace OMA.S_mo_308539
variable {G : Type*} [Group G]
abbrev Z (G : Type*) [Group G] := Subgroup.center G
abbrev Q (G : Type*) [Group G] := G ⧸ Z G
abbrev π := QuotientGroup.mk' (Z G)
theorem main : ∀ (α : Z G ≃* Z G) (s : Q G → G) (_ : ∀ x, π (s x) = x)
  (c : Q G → Q G → Z G) (_ : ∀ x y, s x * s y = (c x y : G) * s (x*y)),
  (∃ F : G ≃* G, ∀ z : Z G, F z = (α z : G)) ↔
  ∃ (β : Q G ≃* Q G) (t : Q G → Z G), ∀ x y,
    α (c x y) * t (x*y) = t x * t y * c (β x) (β y) := by sorry
end OMA.S_mo_308539
