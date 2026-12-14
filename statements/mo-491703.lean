import Mathlib

/-!
# A discontinuous linear functional on an infinite-dimensional Banach space

The question asks which weak form of choice suffices to prove that an infinite-dimensional Banach space
over `ℂ` carries a discontinuous linear functional, noting that a Hamel basis gives one on `ℓ²`.
Formalized here: the existence statement itself, proved with the full axiom of choice (Hamel basis):
on every infinite-dimensional complex Banach space there is a linear functional that is not continuous.

Source: https://mathoverflow.net/questions/491703
-/

namespace OMA.S_mo_491703

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E], ¬ FiniteDimensional ℂ E →
    ∃ f : E →ₗ[ℂ] ℂ, ¬ Continuous f := by
  sorry

end OMA.S_mo_491703
