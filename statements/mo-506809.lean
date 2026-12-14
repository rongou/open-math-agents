import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic

/-!
# Hereditary property of conditional expectations on nested *-subalgebras

Source: https://mathoverflow.net/questions/506809 (question body).

In discussing amenable inclusions of von Neumann algebras `A ⊆ B ⊆ C`, the question notes that
via the characterization by existence of a conditional expectation `E : C → A`, the existence of
a conditional expectation from `C` onto `A` immediately implies the existence of a conditional
expectation from `B` onto `A` (by restriction).
Here `R` is a complex normed `*-algebra`, `A ≤ B ≤ C` are `StarSubalgebra ℂ R`, and a conditional
expectation `E : C →ₗ[ℂ] A` is a contractive, `star`-preserving `ℂ`-linear `A`-bimodule projection.

Credit: @yhay81

Not stated: an elementary proof of the hereditary property of amenability for inclusions of
von Neumann algebras without using the Bannon–Marrakchi–Ozawa conditional expectation
characterization.
-/

namespace OMA.S_mo_506809

/-- A conditional expectation from a `*-subalgebra` `T` onto a smaller `*-subalgebra` `S`
inside a normed `ℂ`-`*-algebra` `R`. -/
def IsCondExp {R : Type} [NormedRing R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]
    {S T : StarSubalgebra ℂ R} (hST : S ≤ T) (E : T →ₗ[ℂ] S) : Prop :=
  (∀ a : S, E ⟨a.1, hST a.2⟩ = a) ∧
  (∀ (a₁ a₂ : S) (t : T), E (⟨a₁.1, hST a₁.2⟩ * t * ⟨a₂.1, hST a₂.2⟩) = a₁ * E t * a₂) ∧
  (∀ t : T, E (star t) = star (E t)) ∧
  (∀ t : T, ‖(E t : R)‖ ≤ ‖(t : R)‖)

/-- If `A ≤ B ≤ C` are `*-subalgebras` of a normed `ℂ`-`*-algebra` and there exists a conditional
expectation `C → A`, then there exists a conditional expectation `B → A`. -/
theorem main :
    ∀ {R : Type} [NormedRing R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]
      {A B C : StarSubalgebra ℂ R} (hAB : A ≤ B) (hBC : B ≤ C),
      (∃ E : C →ₗ[ℂ] A, IsCondExp (hAB.trans hBC) E) →
      ∃ E' : B →ₗ[ℂ] A, IsCondExp hAB E' := by
  sorry

end OMA.S_mo_506809
