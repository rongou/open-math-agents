import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Exponential

/-!
# Characteristic function of a Poisson process with jumps in `ℝ^d`

Source: https://mathoverflow.net/questions/451119, question body ("$N$ is a Poisson process
of intensity $\lambda$ taking values in the set $\{n h, n \in \mathbb{N}\}$ ... for which
$\mathbb{E}(e^{i(u, N(t))}) = \exp[\lambda t (e^{i(u, h)} - 1)]$").

In Mathlib, `ℝ^d` with the Euclidean inner product is `EuclideanSpace ℝ (Fin d)`. For
intensity `λt : ℝ` and vectors `u h : EuclideanSpace ℝ (Fin d)`, we state the characteristic
function identity:
`∑' n : ℕ, (Complex.exp (-(λt : ℂ)) * (λt : ℂ) ^ n / (n.factorial : ℂ)) * Complex.exp (Complex.I * (@inner ℝ _ _ u ((n : ℝ) • h) : ℂ)) = Complex.exp ((λt : ℂ) * (Complex.exp (Complex.I * (@inner ℝ _ _ u h : ℂ)) - 1))`.

Credit: @yhay81

Not stated here: the general Lévy–Khintchine formula or Lévy–Itô decomposition for infinite
Lévy measures.
-/

namespace OMA.S_mo_451119

theorem main :
    ∀ (d : ℕ) (r : ℝ) (u h : EuclideanSpace ℝ (Fin d)),
      (∑' n : ℕ,
        (Complex.exp (-(r : ℂ)) * (r : ℂ) ^ n / (n.factorial : ℂ)) *
          Complex.exp (Complex.I * (@inner ℝ _ _ u ((n : ℝ) • h) : ℂ))) =
      Complex.exp ((r : ℂ) * (Complex.exp (Complex.I * (@inner ℝ _ _ u h : ℂ)) - 1)) := by
  sorry

end OMA.S_mo_451119
