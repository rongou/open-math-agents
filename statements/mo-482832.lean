import Mathlib.Algebra.Group.Action.Defs
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Groupoid

/-! # Reconstructing X from the quotient stack [X/G] → BG via 2-fiber product
Source: https://mathoverflow.net/questions/482832

The question asks whether a space `X` with a `G`-action can be reconstructed from
its quotient stack `[X/G]`, noting that `X` is expected to be equivalent to the
2-fiber product `[X/G] ×_{BG} *` (where the map `[X/G] → BG` is part of the data,
as confirmed in the discussion).

Modeling `[X/G]` as the action groupoid and `BG` as the delooping groupoid of `G`,
the 2-fiber product `[X/G] ×_{BG} *` is the groupoid `HomotopyFiber G X` whose
objects are pairs `(x : X, g : G)` and whose morphisms `(x, g) ⟶ (x', g')` are
elements `h : G` with `h • x = x'` and `h * g = g'`. We formalize that
`HomotopyFiber G X` is equivalent to the discrete groupoid `Discrete X` via
`(x, g) ↦ g⁻¹ • x` and `x ↦ (x, 1)`.

Credit: @yhay81
-/

namespace OMA.S_mo_482832

structure HomotopyFiber (G X : Type) [Group G] [MulAction G X] where
  x : X
  g : G

instance (G X : Type) [Group G] [MulAction G X] :
    CategoryTheory.Groupoid (HomotopyFiber G X) where
  Hom a b := { h : G // h • a.x = b.x ∧ h * a.g = b.g }
  id a := ⟨1, one_smul G a.x, one_mul a.g⟩
  comp f₁ f₂ :=
    ⟨f₂.1 * f₁.1,
      by rw [mul_smul, f₁.2.1, f₂.2.1],
      by rw [mul_assoc, f₁.2.2, f₂.2.2]⟩
  id_comp f := Subtype.ext (mul_one f.1)
  comp_id f := Subtype.ext (one_mul f.1)
  assoc f₁ f₂ f₃ := Subtype.ext (mul_assoc f₃.1 f₂.1 f₁.1).symm
  inv := fun ⟨h, hx, hg⟩ =>
    ⟨h⁻¹,
      by rw [← hx, inv_smul_smul],
      by rw [← hg, inv_mul_cancel_left]⟩
  inv_comp := fun ⟨h, _, _⟩ => Subtype.ext (mul_inv_cancel h)
  comp_inv := fun ⟨h, _, _⟩ => Subtype.ext (inv_mul_cancel h)

theorem main :
    ∀ (G X : Type) [Group G] [MulAction G X],
      ∃ (e : CategoryTheory.Equivalence (HomotopyFiber G X) (CategoryTheory.Discrete X)),
        (∀ p : HomotopyFiber G X, e.functor.obj p = CategoryTheory.Discrete.mk (p.g⁻¹ • p.x)) ∧
        (∀ x : X, e.inverse.obj (CategoryTheory.Discrete.mk x) = ⟨x, 1⟩) := by
  sorry

end OMA.S_mo_482832
