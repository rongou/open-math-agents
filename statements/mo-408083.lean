import Mathlib.Algebra.Lie.Basic

/-!
# Total antisymmetry and Jacobi (IHX) relation for the structure-constant tensor of a Lie algebra

Source: https://mathoverflow.net/questions/408083 (question body).
Credit: @yhay81

The question starts from a Lie algebra `L` whose structure-constant tensor `C(x, y, z)`
(formed via an invariant symmetric bilinear form `B`, i.e., `C(x, y, z) = B ⁅x, y⁆ z`)
is fully antisymmetric and satisfies the Jacobi (IHX) relation.

Here `L` is a Lie algebra over a commutative ring `R`, `B : L →ₗ[R] L →ₗ[R] R` is a
symmetric invariant bilinear form (`∀ x y, B x y = B y x` and
`∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆`), and `C x y z := B ⁅x, y⁆ z`. We state that `C` is
totally antisymmetric (negates under every transposition, vanishes whenever two arguments
coincide, and is invariant under cyclic permutations) and satisfies the Jacobi/IHX identity
`B ⁅⁅x, y⁆, z⁆ w + B ⁅⁅y, z⁆, x⁆ w + B ⁅⁅z, x⁆, y⁆ w = 0`.

Not stated here: the open question on whether all Yutsis trivalent graphs evaluate to a
function of `dim L` alone for general Lie algebras.
-/

namespace OMA.S_mo_408083

theorem main :
    ∀ (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L]
      (B : L →ₗ[R] L →ₗ[R] R),
      (∀ x y : L, B x y = B y x) →
      (∀ x y z : L, B ⁅x, y⁆ z = B x ⁅y, z⁆) →
      let C : L → L → L → R := fun x y z => B ⁅x, y⁆ z
      (∀ x y z : L,
        C y x z = -C x y z ∧
        C x z y = -C x y z ∧
        C z y x = -C x y z ∧
        C x y z = C y z x ∧
        C x y z = C z x y) ∧
      (∀ x y : L, C x x y = 0 ∧ C x y y = 0 ∧ C x y x = 0) ∧
      (∀ x y z w : L, B ⁅⁅x, y⁆, z⁆ w + B ⁅⁅y, z⁆, x⁆ w + B ⁅⁅z, x⁆, y⁆ w = 0) := by
  sorry

end OMA.S_mo_408083
