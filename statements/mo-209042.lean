import Mathlib

/-!
# Growth speed of Brownian motion

Source: https://mathoverflow.net/questions/209042
Credit: @harryxo

For standard Brownian motion $B$, let $E_k$ be the event $B(k)/\sqrt{k}>a$.
The question asks for estimates on the probability of the union of these events
over $n \le k \le m$, in particular when $m=2n$ and $a$ is fixed.
In the comments, the author also asks for a lower bound approaching one when $m=n^2$.

`main` answers the estimation question with Gaussian bounds. The
standard normal upper tail at $a$ is a lower bound. Twice the upper tail at
$a\sqrt{n}/\sqrt{m}$ is an upper bound. The complement probability also has a
bound on any increasing grid of $d+1$ integer times inside the window. It is at
most $d$ standard normal lower tails at $-b$ plus a product of $d$ probabilities
for the successive Gaussian increments. A disproof would exhibit admissible
data violating one of these bounds.

Formalization notes:
* The process is Mathlib's real Brownian motion, on an arbitrary measurable space.
* The union includes both endpoints and uses the strict threshold from the source.
  The first time index is positive so that normalization by its square root is defined.
* The bounds use `gaussianReal 0 1` for the standard normal distribution.
  For $m=2n$ the upper tail argument is $a/\sqrt{2}$.
* In the product bound the increment variance is the distance between
  consecutive grid times, which equals their difference in increasing order.
  The free real parameter $b$ sets the negative threshold at each earlier
  grid time. Geometrically spaced integer times give a quantitative estimate
  for $m=n^2$.
-/

namespace OMA.S_mo_209042

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B μ →
    ∀ (n m : ℕ), 0 < n → n ≤ m → ∀ (a : ℝ), 0 < a →
    let event := {ω | ∃ k : ℕ, n ≤ k ∧ k ≤ m ∧ a < B k ω / Real.sqrt k}
    gaussianReal 0 1 (Set.Ioi a) ≤ μ event ∧
      μ event ≤ 2 * gaussianReal 0 1 (Set.Ioi (a * Real.sqrt n / Real.sqrt m)) ∧
      ∀ (d : ℕ) (t : Fin (d + 1) → ℕ), StrictMono t →
        (∀ i, n ≤ t i ∧ t i ≤ m) → ∀ b : ℝ,
        μ eventᶜ ≤ (d : ℝ≥0∞) * gaussianReal 0 1 (Set.Iio (-b)) +
          ∏ i : Fin d, gaussianReal 0 (nndist (t i.succ : ℝ) (t i.castSucc : ℝ))
            (Set.Iic (a * Real.sqrt (t i.succ) + b * Real.sqrt (t i.castSucc))) := by
  sorry

end OMA.S_mo_209042
