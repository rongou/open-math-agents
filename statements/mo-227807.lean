import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Maximal abelian subalgebras are those equal to their own centralizer

Source: https://mathoverflow.net/questions/227807 (question body:
"maximal abelian in $M$, that is $A' \cap M = A$").

For a commutative ring `R`, an `R`-algebra `M`, and a commutative `R`-subalgebra
`A : Subalgebra R M` (i.e., `∀ a ∈ A, ∀ b ∈ A, a * b = b * a`), the theorem states that `A` is
maximal among commutative `R`-subalgebras of `M` if and only if `A` equals its own centralizer
in `M`: `∀ x : M, (∀ a ∈ A, a * x = x * a) ↔ x ∈ A`.

Credit: @yhay81

Not stated here: von Neumann algebras, Cartan subalgebras, normalizers, or the bimodule /
Jones index question of the post.
-/

namespace OMA.S_mo_227807

/-- A commutative subalgebra `A` of an `R`-algebra `M` is maximal among commutative subalgebras
if and only if `A` equals its own centralizer in `M`. -/
theorem main :
    ∀ (R M : Type) [CommRing R] [Ring M] [Algebra R M] (A : Subalgebra R M),
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) →
      ((∀ B : Subalgebra R M, (∀ x ∈ B, ∀ y ∈ B, x * y = y * x) → A ≤ B → B = A) ↔
        (∀ x : M, (∀ a ∈ A, a * x = x * a) ↔ x ∈ A)) := by
  sorry

end OMA.S_mo_227807
