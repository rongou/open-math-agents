import Mathlib.Algebra.Lie.Basic

/-!
# Maurer-Cartan characterization of deformed Lie brackets `[·, ·] + b`

Source: https://mathoverflow.net/questions/322475 (comment 1 on the question).
In discussing moduli spaces of nilpotent Lie algebras, comment 1 considers bilinear maps
`b : L ⊗ L → L` such that the deformed bracket `[x, y]' := [x, y] + b(x, y)` is again a Lie
algebra law on `L`. We formalize the exact algebraic characterization for any commutative ring
`R` (`CommRing R`), Lie algebra `L` over `R` (`LieRing L`, `LieAlgebra R L`), and `R`-bilinear
map `b : L →ₗ[R] L →ₗ[R] L`: defining `deformedBracket b x y := ⁅x, y⁆ + b x y`, the bracket
`deformedBracket b` is alternating (`∀ x, deformedBracket b x x = 0`) and satisfies the Jacobi
identity (`∀ x y z, deformedBracket b x (deformedBracket b y z) +
deformedBracket b y (deformedBracket b z x) + deformedBracket b z (deformedBracket b x y) = 0`)
if and only if `b` is alternating (`∀ x, b x x = 0`) and satisfies the Maurer-Cartan equation
`(⁅x, b y z⁆ + b x ⁅y, z⁆ + b x (b y z)) + (⁅y, b z x⁆ + b y ⁅z, x⁆ + b y (b z x)) +
(⁅z, b x y⁆ + b z ⁅x, y⁆ + b z (b x y)) = 0` for all `x, y, z : L`.
Credit: @yhay81

Not stated here: constructing a `GL(L)`-invariant compactification or moduli space of filtered
deformations of Carnot-graded nilpotent Lie algebras.
-/

namespace OMA.S_mo_322475

def deformedBracket {R L : Type} [CommRing R] [LieRing L] [LieAlgebra R L]
    (b : L →ₗ[R] L →ₗ[R] L) (x y : L) : L :=
  ⁅x, y⁆ + b x y

theorem main :
    ∀ (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L]
      (b : L →ₗ[R] L →ₗ[R] L),
      ((∀ x : L, deformedBracket b x x = 0) ∧
       (∀ x y z : L,
         deformedBracket b x (deformedBracket b y z) +
         deformedBracket b y (deformedBracket b z x) +
         deformedBracket b z (deformedBracket b x y) = 0)) ↔
      ((∀ x : L, b x x = 0) ∧
       (∀ x y z : L,
         (⁅x, b y z⁆ + b x ⁅y, z⁆ + b x (b y z)) +
         (⁅y, b z x⁆ + b y ⁅z, x⁆ + b y (b z x)) +
         (⁅z, b x y⁆ + b z ⁅x, y⁆ + b z (b x y)) = 0)) := by
  sorry

end OMA.S_mo_322475
