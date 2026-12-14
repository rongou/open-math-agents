import Mathlib.Algebra.Star.StarRingHom
import Mathlib.Algebra.Star.Unitary

/-!
# Inner unitary conjugation is a star-ring automorphism

Source: https://mathoverflow.net/questions/457896 (comment on the question).
In discussing realizing a `K_0`-group homomorphism by a unital `∗`-homomorphism via inductive
limits, a comment suggests replacing a `∗`-homomorphism `φ_{n+1}` by `Ad(u) ∘ φ_{n+1}` where
`u` is a unitary element implementing a unitary equivalence. We formalize the underlying algebraic
fact for any star ring `A` (`Ring A`, `StarRing A`) and unitary element `u : unitary A`:
inner conjugation `x ↦ (u : A) * x * star (u : A)` defines a star-ring equivalence `A ≃⋆+* A`
with inverse `x ↦ star (u : A) * x * (u : A)`.
Credit: @yhay81

Not stated here: realizing `K_0`-group homomorphisms of AF-algebras into unital `C*`-algebras
with the cancellation property.
-/

namespace OMA.S_mo_457896

theorem main :
    ∀ (A : Type) [Ring A] [StarRing A] (u : unitary A),
      ∃ e : A ≃⋆+* A,
        (∀ x : A, e x = (u : A) * x * star (u : A)) ∧
        (∀ x : A, e.symm x = star (u : A) * x * (u : A)) := by
  sorry

end OMA.S_mo_457896
