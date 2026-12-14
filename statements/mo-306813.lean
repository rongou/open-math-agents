import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Algebra.Star.Unitary

/-!
# Adjoint action of the unitary group by *-automorphisms

Source: https://mathoverflow.net/questions/306813 (question body).
In defining fullness of a `II₁` factor `M`, the question considers the adjoint homomorphism
`Ad : U(M) → Aut(M)`, `Ad(u)(x) = u x u*`, which descends to `U(M)/𝕋` because its kernel is
the subgroup of central unitaries (which is `𝕋` when `M` is a factor).

Conventions:
* `R : Type` is a commutative star ring (`[CommRing R] [StarRing R]`) and `A : Type` is a
  unital `R`-*-algebra (`[Ring A] [StarRing A] [Algebra R A] [StarModule R A]`).
* The unitary group is `unitary A` (`Mathlib.Algebra.Star.Unitary`) and *-algebra
  automorphisms are `A ≃⋆ₐ[R] A` (`Mathlib.Algebra.Star.StarAlgHom`).
* We prove that `u ↦ (x ↦ u * x * star u)` defines a family `Ad : unitary A → (A ≃⋆ₐ[R] A)`
  satisfying `Ad 1 = refl`, `Ad (u * v) x = Ad u (Ad v x)`, `(Ad u).symm = Ad u⁻¹`, and
  `Ad u = StarAlgEquiv.refl ↔ (u : A) ∈ Subalgebra.center R A`.

Credit: @yhay81

Not stated here: von Neumann algebras, `II₁` factors, predual pointwise-norm topologies,
bimodules, or the question's query characterizing fullness via `Bimod(M)`.
-/

namespace OMA.S_mo_306813

theorem main :
    ∀ (R A : Type) [CommRing R] [StarRing R] [Ring A] [StarRing A] [Algebra R A] [StarModule R A],
      ∃ Ad : unitary A → (A ≃⋆ₐ[R] A),
        (∀ (u : unitary A) (x : A), Ad u x = (u : A) * x * star (u : A)) ∧
        Ad 1 = StarAlgEquiv.refl R A ∧
        (∀ (u v : unitary A) (x : A), Ad (u * v) x = Ad u (Ad v x)) ∧
        (∀ (u : unitary A), (Ad u).symm = Ad u⁻¹) ∧
        (∀ (u : unitary A), Ad u = StarAlgEquiv.refl R A ↔ (u : A) ∈ Subalgebra.center R A) := by
  sorry

end OMA.S_mo_306813
