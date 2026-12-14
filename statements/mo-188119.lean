import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Behaviour of Markov type under uniform homeomorphism of spheres

Source: https://mathoverflow.net/questions/188119 (question body).
Credit: @yhay81

In the background of the question, the author recalls Keith Ball's definition of Markov type `p`
and Ball's theorem that Hilbert spaces have Markov type 2 (with constant `K = 1`): for every
finite reversible (symmetric) stationary Markov chain with transition matrix `P` on a finite
state space `Fin m` and every map `f : Fin m → H` into a real inner product space `H`,
`∑ i, ∑ j, (P ^ n) i j * ‖f i - f j‖ ^ 2 ≤ n * ∑ i, ∑ j, P i j * ‖f i - f j‖ ^ 2`
for every `n : ℕ`. (For a symmetric stochastic matrix `P`, the uniform distribution is
stationary, so multiplying both sides of the expectation inequality by `m` yields this
summed form.)

Not stated here: the open question about transferring Markov type across uniformly
homeomorphic unit spheres of Banach spaces.
-/

namespace OMA.S_mo_188119

/-- Ball's Markov type 2 inequality for symmetric stochastic transition matrices on `Fin m`
and maps into any real inner product space `H`. -/
theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (m : ℕ) (P : Matrix (Fin m) (Fin m) ℝ),
      P.transpose = P →
      (∀ i j, 0 ≤ P i j) →
      (∀ i, ∑ j, P i j = 1) →
      ∀ (f : Fin m → H) (n : ℕ),
        ∑ i, ∑ j, (P ^ n) i j * ‖f i - f j‖ ^ 2 ≤
          (n : ℝ) * ∑ i, ∑ j, P i j * ‖f i - f j‖ ^ 2 := by
  sorry

end OMA.S_mo_188119
