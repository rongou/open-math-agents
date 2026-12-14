import Mathlib

/-! Source: https://mathoverflow.net/questions/289408 -/

namespace OMA.S_mo_289408

open NormedSpace

/-- A closed finite-codimensional subspace of the dual is norming on a quotient whenever its quotient functionals separate points. -/
theorem main : ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (Y : Submodule ℝ X) [IsClosed (Y : Set X)] (n : ℕ)
    (T : StrongDual ℝ X →L[ℝ] (Fin n → ℝ)),
    (∀ z : X ⧸ Y, (∀ f : StrongDual ℝ (X ⧸ Y), T (f.comp Y.mkQL) = 0 → f z = 0) →
      z = 0) →
    ∃ C : ℝ, 0 < C ∧ ∀ z : X ⧸ Y, ∃ f : StrongDual ℝ (X ⧸ Y),
      T (f.comp Y.mkQL) = 0 ∧ ‖f‖ ≤ 1 ∧ ‖z‖ ≤ C * ‖f z‖ := by sorry

end OMA.S_mo_289408
