import Mathlib

/-! Working with quadratic Lie algebras
https://mathoverflow.net/questions/30176

We test unrestricted existence in the linear symmetric monoidal category of
finite-dimensional rational vector spaces. A quadratic Lie algebra is encoded
by its Lie bracket and symmetric, nondegenerate, invariant bilinear form. The
universal property is internal to this category: all test algebras are finite
dimensional, and the structure and test maps preserve the commutator bracket.
-/

namespace OMA.S_mo_30176

theorem main :
    ∀ (L : Type) [LieRing L] [LieAlgebra ℚ L] [Module.Finite ℚ L]
      (B : L →ₗ[ℚ] L →ₗ[ℚ] ℚ),
      (∀ x y, B x y = B y x) →
      (∀ x, (∀ y, B x y = 0) → x = 0) →
      (∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) →
      ∃ (U : Type) (_ : Ring U) (_ : Algebra ℚ U) (_ : Module.Finite ℚ U)
        (i : L →ₗ[ℚ] U),
        (∀ x y, i ⁅x, y⁆ = i x * i y - i y * i x) ∧
        ∀ (A : Type) [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
          (f : L →ₗ[ℚ] A),
          (∀ x y, f ⁅x, y⁆ = f x * f y - f y * f x) →
          ∃! g : U →ₐ[ℚ] A, ∀ x, g (i x) = f x := by
  sorry

end OMA.S_mo_30176
