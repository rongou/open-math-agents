import Mathlib

/-!
# Stochastic dominance, coupling

Source: https://mathoverflow.net/questions/289930 (asked by TOM, 2018-01-04, pr.probability)
Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)

Question (verbatim): "Let $X,Y$ be positive random variables on some probability space $\Omega$
such that $\mathbb{P}(X>x)\leq \mathbb{P}(Y>x)$. Can one remove a set of measure zero (with
respect to both distributions) from $\Omega$ so that in the new probability space we could couple
$X,Y$ so that we would have $Y=X+Z$, where $Z$ is some positive random variable?"

How each notion is read:
* "probability space Ω": a type `Ω : Type` with a σ-algebra and a measure `P` satisfying
  `IsProbabilityMeasure P`.
* "positive random variables X, Y": measurable `X Y : Ω → ℝ` with `0 < X ω` and `0 < Y ω` for
  every `ω`. (Strict positivity is the strongest reading of the hypothesis.)
* "P(X > x) ≤ P(Y > x)": for every real `x`, `P {ω | x < X ω} ≤ P {ω | x < Y ω}`. This is
  first-order stochastic dominance of `Y` over `X`.
* "remove a set of measure zero from Ω": a set `N : Set Ω` with `P N = 0`. Then "the new
  probability space" is `Ω \ N` with the restriction of `P`.
* "couple X, Y in the new probability space": random variables `X' Y'` on that space with
  `X' =ᵈ X` and `Y' =ᵈ Y`. We take `X' Y' : Ω → ℝ` measurable on all of `Ω`; their values on
  the null set `N` change nothing, so the distribution conditions read `P.map X' = P.map X` and
  `P.map Y' = P.map Y`.
* "Y = X + Z with Z some positive random variable": a measurable `Z : Ω → ℝ` with
  `0 ≤ Z ω` and `Y' ω = X' ω + Z ω` for every `ω ∉ N`. "Positive" must mean nonnegative here:
  with `X = Y`, a strictly positive `Z` is impossible. Nonnegativity is also the weakest reading
  of the conclusion.

The coupling must live on the given space `Ω` minus a null set. It may not live on a new,
enlarged space, because the question says "remove a set of measure zero ... from Ω so that in
the new probability space". On a new space the answer is a classical yes: by Strassen's theorem,
or explicitly by the quantile coupling `X' = F_X⁻¹(U)`, `Y' = F_Y⁻¹(U)` with `U` uniform on
`[0,1]`. That reading is not the statement below.

`main` states the affirmative answer under the on-`Ω` reading. It is false when `Ω` has atoms of
unequal mass. Take `Ω = Bool` and `P = (1/3)·δ_false + (2/3)·δ_true`, with `X false = 2`,
`X true = 1`, `Y false = 1`, `Y true = 2`. Any `X' =ᵈ X` must equal `2` at `false`, the only
atom of mass `1/3`. Any `Y' =ᵈ Y` must equal `1` at `false`. Since `false` has positive mass,
`Y' ≥ X'` fails on a set of positive measure.
-/

open MeasureTheory

namespace OMA.S_mo_289930

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ), Measurable X → Measurable Y → (∀ ω, 0 < X ω) → (∀ ω, 0 < Y ω) →
    (∀ x : ℝ, P {ω | x < X ω} ≤ P {ω | x < Y ω}) →
    ∃ N : Set Ω, P N = 0 ∧ ∃ X' Y' Z : Ω → ℝ, Measurable X' ∧ Measurable Y' ∧ Measurable Z ∧
      P.map X' = P.map X ∧ P.map Y' = P.map Y ∧ ∀ ω ∉ N, 0 ≤ Z ω ∧ Y' ω = X' ω + Z ω := by
  sorry

end OMA.S_mo_289930
