import Mathlib

namespace OMA.S_mo_267503

/-- A concrete domain obstruction for MathOverflow 267503. The sequence
`yₙ = 1/(n+1)` is square summable, whereas the formal diagonal action
`(Vy)ₙ = n/(n+1)` is not. Thus for the standard unbounded diagonal
multiplication operator, an initial state may belong to the domain of
`H₀ = 0` but not to the domain of `V`. Self-adjointness and the evolution
itself are not formalized here.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    Summable (fun n : ℕ => (1 / ((n : ℝ)+1))^2) ∧
    ¬ Summable (fun n : ℕ => ((n : ℝ)/((n : ℝ)+1))^2) := by
  sorry

end OMA.S_mo_267503