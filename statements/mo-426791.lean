import Mathlib

/-!
# The Picard-Lindelöf existence theorem

The question asks whether the Picard existence and uniqueness theorem can be proved from the implicit
function theorem. Formalized here: the existence half of the Picard-Lindelöf theorem, in Mathlib's
formulation: if `f(t, ·)` is Lipschitz with constant `K` on the closed ball of radius `a` around `x₀`,
`f(·, x)` is continuous on `[tmin, tmax]`, `‖f‖ ≤ L` there, and `L · max(tmax - t₀, t₀ - tmin) ≤ a`,
then on a Banach space the initial value problem `α' = f(t, α)`, `α(t₀) = x₀` has a solution on
`[tmin, tmax]`.

Source: https://mathoverflow.net/questions/426791
-/

namespace OMA.S_mo_426791

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E → E) (tmin tmax : ℝ)
    (t₀ : Set.Icc tmin tmax) (x₀ : E) (a L K : NNReal),
    IsPicardLindelof f t₀ x₀ a 0 L K →
    ∃ α : ℝ → E, α t₀ = x₀ ∧ ∀ t ∈ Set.Icc tmin tmax, HasDerivWithinAt α (f t (α t)) (Set.Icc tmin tmax) t := by
  sorry

end OMA.S_mo_426791
