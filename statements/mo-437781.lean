import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Lie–Trotter / Chernoff-type product limit `(g(t / n))^n → exp(t • a)` in a Banach algebra

Source: https://mathoverflow.net/questions/437781, question body ("What he essentially claims
is that the sequence of Moyal $*$-products $\exp(-itH/n) * \dots * \exp(-itH/n)$ ($n$ products)
converges to $\exp^*(-itH)$ ... The justification he gives is that $\exp^*(-itH/n)$ differs
from $\exp(-itH/n)$ by a factor of $\mathcal{O}(1/n^2)$").

In Mathlib, a real Banach algebra is `[NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]`,
and the exponential series is `NormedSpace.exp`. We formalize the abstract convergence
step: if `g : ℝ → A` agrees with `ε ↦ NormedSpace.exp (ε • a)` up to `O(ε^2)` near `0`
(`∃ δ > 0, ∃ C ≥ 0, ∀ ε, |ε| ≤ δ → ‖g ε - NormedSpace.exp (ε • a)‖ ≤ C * ε ^ 2`), then
for every `t : ℝ`, `(g (t / n)) ^ n → NormedSpace.exp (t • a)` as `n → ∞`.

Credit: @yhay81

Not stated here: the `O(ε^2)` bound for the Moyal star-product of phase-space exponentials
`exp(-i t H / n)` or the regularity assumptions on the Hamiltonian `H`.
-/

namespace OMA.S_mo_437781

open Filter Topology

theorem main :
    ∀ (A : Type) [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]
      (a : A) (g : ℝ → A),
      (∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
        ∀ ε : ℝ, |ε| ≤ δ → ‖g ε - NormedSpace.exp (ε • a)‖ ≤ C * ε ^ 2) →
      ∀ t : ℝ,
        Tendsto (fun n : ℕ => (g (t / (n : ℝ))) ^ n) atTop
          (𝓝 (NormedSpace.exp (t • a))) := by
  sorry

end OMA.S_mo_437781
