import Mathlib
/-! # Extrapolated Integral operator (compactness)
https://mathoverflow.net/questions/436715

Necessary identity-semigroup case: both the extrapolation and Favard norms coincide with the original norm (resolvent parameter one). -/
namespace OMA.S_mo_436715
open MeasureTheory Set
theorem main : ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (t : ℝ) (_ : 0 < t) (B : ℝ → X →L[ℝ] X),
    (∀ s ∈ Icc 0 t, IsCompactOperator (B s)) →
    (∀ x, IntegrableOn (fun s => B s x) (Ioc 0 t)) →
    ∃ K : Set (WeakSpace ℝ X), IsCompact K ∧
      ∀ x : X, ‖x‖ ≤ 1 → (∫ s in Ioc 0 t, B s x) ∈ K := by sorry
end OMA.S_mo_436715
