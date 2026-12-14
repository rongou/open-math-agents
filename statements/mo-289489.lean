import Mathlib

namespace OMA.S_mo_289489

/-- For any real polynomial `P`, the equation `log (x / (1 - x)) + P(x) = 0` has only finitely
many solutions in the open 1-simplex `(0, 1)`. -/
theorem main :
    ∀ (P : Polynomial ℝ),
      Set.Finite {x : ℝ | 0 < x ∧ x < 1 ∧ Real.log (x / (1 - x)) + Polynomial.eval x P = 0} := by
  sorry

end OMA.S_mo_289489
