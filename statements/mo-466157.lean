import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Hecke algebra H(K_1 \ GL_n(F) / K_1)

Source: https://mathoverflow.net/questions/466157 (question body: `GL_n(O)` is the group of
`n × n` matrices with entries in `O` whose inverse also has entries in `O`, and
`K_1 := {X ∈ GL_n(O) | X ≡ I_n mod m}` is a subgroup of `GL_n(O)`).
Credit: @yhay81

For any commutative ring `R`, ideal `I : Ideal R`, and `n : ℕ`, we state:
1. A matrix `A : Matrix (Fin n) (Fin n) R` is invertible over `R` (`IsUnit A`) if and only if
   `A.det` is a unit in `R` (`IsUnit A.det`).
2. The principal congruence subset
   `{X : Matrix.GeneralLinearGroup (Fin n) R | ∀ i j, X.val i j - (1 : Matrix (Fin n) (Fin n) R) i j ∈ I}`
   is a normal subgroup of `Matrix.GeneralLinearGroup (Fin n) R`.

Not stated here: the structure of the Hecke algebra `H(K_1 \ GL_n(F) / K_1)` over a
non-Archimedean local field `F`.
-/

namespace OMA.S_mo_466157

theorem main :
    (∀ (R : Type) [CommRing R] (n : ℕ) (A : Matrix (Fin n) (Fin n) R),
      IsUnit A ↔ IsUnit A.det) ∧
    (∀ (R : Type) [CommRing R] (I : Ideal R) (n : ℕ),
      ∃ K₁ : Subgroup (Matrix.GeneralLinearGroup (Fin n) R),
        K₁.Normal ∧
        ∀ X : Matrix.GeneralLinearGroup (Fin n) R,
          X ∈ K₁ ↔
            ∀ i j : Fin n,
              (X : Matrix (Fin n) (Fin n) R) i j - (1 : Matrix (Fin n) (Fin n) R) i j ∈ I) := by
  sorry

end OMA.S_mo_466157
