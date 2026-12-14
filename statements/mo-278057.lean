import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Convergence of the rational Heron sequence to `√q`

Source: https://mathoverflow.net/questions/278057, question body.

As its concrete example of a rational recursive sequence converging to a possibly irrational
real number, the question states that for any fixed rational number `q > 0`, the sequence
defined recursively by `a_0 = 1` and `a_{n+1} = (1 / 2) * (a_n + q / a_n)` satisfies
`lim_{n → ∞} a_n = √q`.

We define `heronSeq q : ℕ → ℚ` recursively over `ℚ` and state convergence of the coerced
sequence `(fun n => (heronSeq q n : ℝ))` to `Real.sqrt (q : ℝ)` along `Filter.atTop`.

Credit: @yhay81

Not stated here: the question's general model-theoretic discussion about moving between first-
and second-order models via recursion.
-/

namespace OMA.S_mo_278057

/-- The rational Heron / Babylonian sequence starting at `1` for `q : ℚ`. -/
def heronSeq (q : ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => (heronSeq q n + q / heronSeq q n) / 2

/-- For every rational `q > 0`, the Heron sequence converges to `√q` in `ℝ`. -/
theorem main :
    ∀ q : ℚ, 0 < q →
      Filter.Tendsto (fun n => (heronSeq q n : ℝ)) Filter.atTop (nhds (Real.sqrt (q : ℝ))) := by
  sorry

end OMA.S_mo_278057
