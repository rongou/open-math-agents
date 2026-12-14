import Mathlib.Combinatorics.Quiver.Path
import Mathlib.Algebra.FreeMonoid.Basic

/-!
# Free category on a one-object quiver equals the free monoid

Source: https://mathoverflow.net/questions/266266 (question body: the compatibility between the
free-category-on-quivers and free-monoid-on-sets left adjoints under categorical delooping of
a set as a one-object quiver).

Conventions: for any type `α : Type`, `OneObj α` is the one-object quiver with unique vertex
`OneObj.pt` and arrow type `α`. The endomorphism monoid of `OneObj.pt` in the free path
category is `Quiver.Path (OneObj.pt : OneObj α) OneObj.pt` with multiplication `Quiver.Path.comp`
and identity `Quiver.Path.nil`. We state that there exists a monoid isomorphism
`e : Quiver.Path (OneObj.pt : OneObj α) OneObj.pt ≃* FreeMonoid α` sending each length-1 path
`Quiver.Path.nil.cons a` to the generator `FreeMonoid.of a`.

Credit: @yhay81

Not stated here: the main question on the directed-homotopy geometric realization and
fundamental monoid of the adjunction cylinder diagram.
-/

namespace OMA.S_mo_266266

/-- The one-object quiver whose arrows are the elements of `α`. -/
inductive OneObj (α : Type) : Type
  | pt

instance (α : Type) : Quiver (OneObj α) where
  Hom _ _ := α

/-- The monoid structure on loops in `OneObj α` under path composition. -/
instance (α : Type) : Monoid (Quiver.Path (OneObj.pt : OneObj α) OneObj.pt) where
  one := Quiver.Path.nil
  mul p q := p.comp q
  one_mul := Quiver.Path.nil_comp
  mul_one := Quiver.Path.comp_nil
  mul_assoc := Quiver.Path.comp_assoc

/-- For any type `α`, the loop monoid of the one-object quiver `OneObj α` is canonically
isomorphic as a monoid to `FreeMonoid α`, sending each single-edge path to the corresponding
generator `FreeMonoid.of a`. -/
theorem main :
    ∀ (α : Type),
      ∃ e : Quiver.Path (OneObj.pt : OneObj α) OneObj.pt ≃* FreeMonoid α,
        ∀ a : α, e (Quiver.Path.nil.cons a) = FreeMonoid.of a := by
  sorry

end OMA.S_mo_266266
