import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Contraction and telescoping bounds for Cesàro averages

Source: https://mathoverflow.net/questions/191895 (question body, P.S. defining `A_n(T)`).
Conventions: For a real normed space `E` (`NormedAddCommGroup E`, `NormedSpace ℝ E`) and a
continuous linear operator `T : E →L[ℝ] E`, the `n`-th Cesàro average is
`cesaroAvg E T n := ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, T ^ j` (using the ring structure on
`E →L[ℝ] E` where multiplication is composition and `1` is the identity). This formalizes the
fundamental norm and telescoping identities for a contraction (`‖T‖ ≤ 1`) and `n > 0`:
`‖A_n‖ ≤ 1`, `T * A_n = A_n * T`, `(T - 1) * A_n = (1/n) • (T^n - 1)`, and
`‖(T - 1) * A_n‖ ≤ 2 / n`.
Credit: @yhay81

Not stated here: Akcoglu's ergodic maximal inequality on `L^p` (`1 < p < ∞`) and the open problem
of extending it to positive power-bounded operators.
-/

namespace OMA.S_mo_191895

/-- The `n`-th Cesàro average `A_n(T) = n⁻¹ ∑_{j=0}^{n-1} T^j` of a continuous linear operator. -/
noncomputable def cesaroAvg (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (n : ℕ) : E →L[ℝ] E :=
  ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, T ^ j

/-- For a contraction `T : E →L[ℝ] E` (`‖T‖ ≤ 1`) and `n > 0`, the Cesàro average `A_n = cesaroAvg E T n`
satisfies `‖A_n‖ ≤ 1`, `T * A_n = A_n * T`, `(T - 1) * A_n = (n : ℝ)⁻¹ • (T ^ n - 1)`, and
`‖(T - 1) * A_n‖ ≤ 2 / n`. -/
theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (T : E →L[ℝ] E) (n : ℕ),
      ‖T‖ ≤ 1 → 0 < n →
      ‖cesaroAvg E T n‖ ≤ 1 ∧
      T * cesaroAvg E T n = cesaroAvg E T n * T ∧
      (T - 1) * cesaroAvg E T n = ((n : ℝ)⁻¹) • (T ^ n - 1) ∧
      ‖(T - 1) * cesaroAvg E T n‖ ≤ 2 / (n : ℝ) := by
  sorry

end OMA.S_mo_191895
