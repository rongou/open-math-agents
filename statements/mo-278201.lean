import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Poisson subordination of a finite-state Markov chain

Source: https://mathoverflow.net/questions/278201 (comment by Synia on the unanswered question).

The comment illustrates subordination of Markov processes with the discrete-time Markov chain
subordinated by a unit-intensity Poisson process $(N_t)_{t \ge 0}$: if $M$ is a stochastic matrix
with $\mathbb{E}(f(X_k) \mid X_0 = x) = (M^k f)(x)$, then conditioning on $N_t = k$ yields
$\mathbb{E}(f(X_{N_t}) \mid X_0 = x) = e^{t(M - I)} f(x)$.

Here a finite state space is represented by a `Fintype α` with `[DecidableEq α]`, a stochastic
matrix `M : Matrix α α ℝ` has nonnegative entries (`0 ≤ M i j`) and row sums equal to `1`
(`∑ j, M i j = 1`), and $e^{t(M - I)}$ is `NormedSpace.exp (t • (M - 1))`. We state that for
every `t ≥ 0`:
1. `∑' k : ℕ, (Real.exp (-t) * t ^ k / (k.factorial : ℝ)) • (M ^ k) = NormedSpace.exp (t • (M - 1))`;
2. for every `f : α → ℝ`,
   `∑' k : ℕ, (Real.exp (-t) * t ^ k / (k.factorial : ℝ)) • (M ^ k *ᵥ f) = NormedSpace.exp (t • (M - 1)) *ᵥ f`;
3. `NormedSpace.exp (t • (M - 1))` is itself a stochastic matrix.

Credit: @yhay81

Not stated here: Bismut's asymptotic formula for the heat kernel of the Laplace-Beltrami operator
on a manifold, its extension to the Hodge-Kodaira or Dirac Laplacian, or the Feynman-Kac formula
discussed in the question and other comments.
-/

namespace OMA.S_mo_278201

/-- A real square matrix is row-stochastic if all its entries are nonnegative and each row sums
to `1`. -/
def IsStochastic {α : Type*} [Fintype α] (M : Matrix α α ℝ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ (∀ i, ∑ j, M i j = 1)

/-- Poisson subordination of a finite-state Markov chain with stochastic transition matrix `M`:
conditioning on a unit-intensity Poisson process gives the continuous-time transition semigroup
`NormedSpace.exp (t • (M - 1))`, which is itself stochastic for all `t ≥ 0`. -/
theorem main :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℝ),
      IsStochastic M →
      ∀ t : ℝ, 0 ≤ t →
        (∑' k : ℕ, (Real.exp (-t) * t ^ k / (k.factorial : ℝ)) • (M ^ k) =
          NormedSpace.exp (t • (M - 1))) ∧
        (∀ f : α → ℝ,
          ∑' k : ℕ, (Real.exp (-t) * t ^ k / (k.factorial : ℝ)) • (Matrix.mulVec (M ^ k) f) =
            Matrix.mulVec (NormedSpace.exp (t • (M - 1))) f) ∧
        IsStochastic (NormedSpace.exp (t • (M - 1))) := by
  sorry

end OMA.S_mo_278201
