import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.CategoryTheory.Functor.Basic

/-!
# Loday's categories `P(A)` and `C_U` for polynomial resolutions of a `k`-algebra

Source: https://mathoverflow.net/questions/347312 (question body).
Credit: @yhay81

In setting up Loday's simplicial polynomial resolution of a commutative `k`-algebra `A`,
the question defines:
* `P(A)`: objects are pairs `(i, α)` where `α : k[x_1, ..., x_i] →ₐ[k] A`, and morphisms
  `(i, α) → (i', α')` are `k`-algebra homomorphisms `f : k[x_1, ..., x_i] →ₐ[k] k[x_1, ..., x_{i'}]`
  with `α'.comp f = α`.
* `C_U`: the category of elements of the forgetful functor `U : P(A) → Alg`, with objects
  `(i, α, x)` where `x ∈ k[x_1, ..., x_i]`, and morphisms `(i, α, x) → (i', α', x')` being
  morphisms `f` in `P(A)` such that `f x = x'`.

Here we define the object types `PAObj k A` and `CUObj k A` and morphism types `PAHom`
and `CUHom`, and state that:
1. `PAObj k A` and `CUObj k A` carry `CategoryTheory.SmallCategory` structures whose
   morphisms are `PAHom` and `CUHom`, with identity `AlgHom.id` and composition
   `AlgHom.comp`.
2. There is a faithful forgetful functor `F : CUObj k A ⥤ PAObj k A` sending `(i, α, x)`
   to `(i, α)`.
3. For every morphism `f : CUHom X Y`, the evaluation map `X ↦ X.alg X.elem` is
   invariant: `Y.alg Y.elem = X.alg X.elem`.

Not stated here: the main question's inquiry about the simplicial resolution `P_*` and
the cotangent complex.
-/

namespace OMA.S_mo_347312

open CategoryTheory

/-- An object `(i, α)` of Loday's category `P(A)`. -/
structure PAObj (k A : Type) [CommRing k] [CommRing A] [Algebra k A] where
  dim : ℕ
  alg : MvPolynomial (Fin dim) k →ₐ[k] A

/-- A morphism `(i, α) → (i', α')` in `P(A)`. -/
structure PAHom {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (X Y : PAObj k A) where
  hom : MvPolynomial (Fin X.dim) k →ₐ[k] MvPolynomial (Fin Y.dim) k
  comm : Y.alg.comp hom = X.alg

/-- An object `(i, α, x)` of the category of elements `C_U`. -/
structure CUObj (k A : Type) [CommRing k] [CommRing A] [Algebra k A] where
  base : PAObj k A
  elem : MvPolynomial (Fin base.dim) k

/-- A morphism `(i, α, x) → (i', α', x')` in `C_U`. -/
structure CUHom {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (X Y : CUObj k A) where
  toPA : PAHom X.base Y.base
  map_elem : toPA.hom X.elem = Y.elem

theorem main : ∀ (k : Type) [CommRing k] (A : Type) [CommRing A] [Algebra k A],
    (∃ (_ : SmallCategory (PAObj k A)) (_ : SmallCategory (CUObj k A)),
      ∃ F : CUObj k A ⥤ PAObj k A,
        (∀ X, F.obj X = X.base) ∧
        (∀ (X Y : CUObj k A) (f g : X ⟶ Y), F.map f = F.map g → f = g)) ∧
    (∀ (X Y : CUObj k A) (f : CUHom X Y),
      Y.base.alg Y.elem = X.base.alg X.elem) := by
  sorry

end OMA.S_mo_347312
