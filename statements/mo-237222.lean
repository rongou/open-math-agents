import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Basic

/-!
# Basic closed semialgebraic sets and affine-linear polyhedra

Source: https://mathoverflow.net/questions/237222 (question body, General Setup and Special Case).
Credit: @yhay81

The question considers `k` real polynomials `f_i` in `n` real variables and the basic closed
semialgebraic set `V = {x ∈ ℝⁿ | ∀ i, f_i(x) ≥ 0}`, noting that in the special case where
each `f_i` is affine-linear, `V` is an intersection of closed half-spaces (hence closed and
convex).

Here `V` is formalized in `Fin n → ℝ` with `MvPolynomial.eval x (f i) ≥ 0`. We state that
`V` is always closed, and if every `f i` has the affine-linear form
`C (c i) + ∑ j, C (a i j) * X j`, then `V` is convex.

Not stated here: the open question on efficient CW-complex algorithms for squarefree
semialgebraic sets.
-/

namespace OMA.S_mo_237222

theorem main :
    ∀ (n k : ℕ) (f : Fin k → MvPolynomial (Fin n) ℝ),
      let V : Set (Fin n → ℝ) := {x | ∀ i : Fin k, 0 ≤ MvPolynomial.eval x (f i)}
      IsClosed V ∧
      ((∀ i : Fin k, ∃ (c : ℝ) (a : Fin n → ℝ),
          f i = MvPolynomial.C c + ∑ j : Fin n, MvPolynomial.C (a j) * MvPolynomial.X j) →
        Convex ℝ V) := by
  sorry

end OMA.S_mo_237222
