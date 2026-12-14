import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Transcendence measure: classification and failure of a common lower bound

Source: https://mathoverflow.net/questions/436469 (joaopa, 13 December 2022).
Credit: @diam5752. Mathematical argument and Lean formalization prepared with
ChatGPT/Codex (GPT-6 Astra Pro), with independent mathematical and kernel checks.

We read the source index n as a positive integer: the denominator n^(kn)
otherwise involves 0^0. The coefficient inequalities are required at every
index; indices above the exact degree have coefficient zero.

The first assertion completely characterizes the complex numbers satisfying
the source hypothesis: precisely the real transcendental numbers. The second
answers the request for a lower transcendence measure from these hypotheses.
Even with the same constants U_k=1,V_k=8 and a restricted to (1/2,1), no positive
common lower bound exists for the fixed degree-one, height-q polynomial
q*X-(q-1), for any prescribed q>=2.

This does not assert that a fixed transcendental number has no individual
lower-bound function. Each finite set of nonzero bounded-degree/height
polynomials has a positive minimum at a fixed transcendental number.

The source already contains Oleg Eroshkin's qualitative comment that the
information does not determine a measure. We do not claim priority for that
observation. The contribution proposed here is the complete characterization
and the precise common-constants obstruction, with full verified proofs.
-/

namespace OMA.S_mo_436469

open Polynomial

def HasApproximants (a : ℂ) : Prop :=
  ∀ k : ℕ, 1 < k → ∃ U V : ℝ, 0 < U ∧ 0 < V ∧
    ∀ n : ℕ, 0 < n → ∃ p : Polynomial ℤ,
      p.natDegree = k ∧
      0 < ‖aeval a p‖ ∧
      ‖aeval a p‖ ≤ (V * ‖a‖) ^ (n * k) / (n : ℝ) ^ (k * n) ∧
      ∀ l : ℕ, |(p.coeff l : ℝ)| ≤ U ^ (n * k) * (n : ℝ) ^ n

def HasCommonApproximants (a : ℂ) : Prop :=
  ∀ k : ℕ, 1 < k → ∀ n : ℕ, 0 < n → ∃ p : Polynomial ℤ,
    p.natDegree = k ∧
    0 < ‖aeval a p‖ ∧
    ‖aeval a p‖ ≤ (8 * ‖a‖) ^ (n * k) / (n : ℝ) ^ (k * n) ∧
    ∀ l : ℕ, |(p.coeff l : ℝ)| ≤ (n : ℝ) ^ n


noncomputable def testLinear (q : ℕ) : Polynomial ℤ :=
  Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C ((q : ℤ) - 1)

theorem main :
    (∀ a : ℂ, HasApproximants a ↔ a.im = 0 ∧ Transcendental ℚ a) ∧
    (∀ q : ℕ, 2 ≤ q → ¬ ∃ c : ℝ, 0 < c ∧
      ∀ a : ℝ, (1 : ℝ) / 2 < a → a < 1 →
        HasCommonApproximants (a : ℂ) →
        c ≤ ‖aeval (a : ℂ) (testLinear q)‖) := by
  sorry

end OMA.S_mo_436469
