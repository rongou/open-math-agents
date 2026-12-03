import Mathlib

/-!
# McDiarmid's inequality on normed spaces

Source: https://mathoverflow.net/questions/186728 (asked by Manuel Schmidt, 2014-11-10)
Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)

The question, verbatim: "McDiarmid's inequality says if a function `f : 𝒳ⁿ → ℝ` has the
property that
`sup_{x_1,…,x_n,x'_i ∈ 𝒳} |f(x_1,…,x_n) - f(x_1,…,x_{i-1},x'_i,x_{i+1},…,x_n)| ≤ c_i, 1 ≤ i ≤ n`
then
`P(f(x_1,…,x_n) - 𝔼 f(x_1,…,x_n) > t) ≤ exp(-2t² / ∑_{i=1}^n c_i)`.
Is it possible to use an `f : 𝒳ⁿ → 𝕄` to some normed space `(𝕄, ‖·‖)` and
`sup_{x_1,…,x_n,x'_i ∈ 𝒳} ‖f(x_1,…,x_n) - f(x_1,…,x_{i-1},x'_i,x_{i+1},…,x_n)‖ ≤ c_i, 1 ≤ i ≤ n`
such that the inequality holds?"

The yes/no question is whether McDiarmid's inequality carries over verbatim to functions with
values in a normed space; `main` states that it does, for every normed space. How the notions
are read:
* `𝒳` is an arbitrary measurable space `X`, and `x_1, …, x_n` are independent `X`-valued random
  variables, i.e. the point `x : Fin n → X` is drawn from the product `Measure.pi μ` of
  probability measures `μ i` on `X` (as in McDiarmid's inequality; the i.i.d. case is
  `μ i = ν` for all `i`). Coordinates are indexed by `Fin n` instead of `1, …, n`.
* `(𝕄, ‖·‖)` is a real normed space `M`; it is taken complete so that `𝔼 f` is the Bochner
  integral `∫ z, f z ∂(Measure.pi μ)` (for `n` fixed, bounded differences make `f` bounded,
  and `f` is assumed strongly measurable, so this is the genuine expectation).
* the bounded-differences hypothesis `sup ‖f(x) - f(x with x_i replaced by x'_i)‖ ≤ c_i` is
  `∀ x i y, ‖f x - f (Function.update x i y)‖ ≤ c i`.
* in a normed space `f - 𝔼 f > t` is read as `‖f - 𝔼 f‖ > t` (the only meaning it can have
  there, matching the replacement of `|·|` by `‖·‖` in the hypothesis), for every `t > 0`
  (the range of `t` in McDiarmid's inequality); the probability is the `Measure.pi μ`-measure
  of the event, compared in `ℝ≥0∞`.
* the denominator: the question's display has `∑ c_i`, a misprint of McDiarmid's
  `∑ c_i²` (with `∑ c_i` the bound is not invariant under scaling `f ↦ λ f`, `c ↦ λ c`, and it
  already fails for real-valued `f`); we state the standard reading `∑ i, c i ^ 2`.
  If `∑ c_i² = 0` the right side is `exp 0 = 1` (Lean's `x / 0 = 0`), a trivially true bound.
-/

namespace OMA.S_mo_186728

open MeasureTheory

/-- McDiarmid's inequality, verbatim, for functions of `n` independent coordinates with values
in a normed space: bounded differences `c i` give
`P(‖f - 𝔼 f‖ > t) ≤ exp(-2 t² / ∑ c_i²)` for all `t > 0`. -/
theorem main : ∀ (n : ℕ) (X : Type) [MeasurableSpace X] (μ : Fin n → Measure X),
    (∀ i, IsProbabilityMeasure (μ i)) →
    ∀ (M : Type) [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]
      (f : (Fin n → X) → M) (c : Fin n → ℝ),
      StronglyMeasurable f →
      (∀ (x : Fin n → X) (i : Fin n) (y : X), ‖f x - f (Function.update x i y)‖ ≤ c i) →
      ∀ t : ℝ, 0 < t →
        Measure.pi μ {x | t < ‖f x - ∫ z, f z ∂(Measure.pi μ)‖} ≤
          ENNReal.ofReal (Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2)) := by
  sorry

end OMA.S_mo_186728
