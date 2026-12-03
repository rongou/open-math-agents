import Mathlib

/-!
# A basis of the Banach space $L^p(\mathbb T^\omega)$ consisting of characters

Source: https://mathoverflow.net/questions/313323
Credit: @jwr404

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_313323

open Filter MeasureTheory
open scoped BigOperators

/-- The infinite-dimensional compact torus `𝕋^ω = ℕ → Circle`. -/
abbrev TorusOmega : Type := ℕ → Circle

/-- A sequence `(e_n)` in a complex Banach space `E` is a Schauder basis if every `x ∈ E`
has a unique expansion `x = ∑_{k=0}^∞ c_k e_k` converging in norm. -/
def IsSchauderBasis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (e : ℕ → E) : Prop :=
  ∀ x : E, ∃! c : ℕ → ℂ,
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, c k • e k) atTop (nhds x)

/-- An element of `L^p(𝕋^ω, μ)` represents a continuous character of `𝕋^ω` if it agrees
`μ`-almost everywhere with a continuous group homomorphism `𝕋^ω →* Circle`. -/
def IsCharacterElem [MeasurableSpace TorusOmega] {p : ENNReal} {μ : Measure TorusOmega}
    (f : Lp ℂ p μ) : Prop :=
  ∃ χ : TorusOmega →* Circle, Continuous χ ∧ ∀ᵐ t ∂μ, f t = (χ t : ℂ)

/-- Problem of Aleksander Pełczyński (Lviv Scottish Book, Vol. 0, p. 15):
For every `1 < p < ∞` with `p ≠ 2`, does the complex Banach space `L^p(𝕋^ω)` (with normalized
Haar probability measure `μ`) admit a Schauder basis consisting of continuous characters of `𝕋^ω`? -/
theorem main :
    ∀ [MeasurableSpace TorusOmega] [BorelSpace TorusOmega],
    ∀ (p : ENNReal) [Fact (1 ≤ p)], 1 < p → p ≠ ⊤ → p ≠ 2 →
      ∀ (μ : Measure TorusOmega) [IsProbabilityMeasure μ] [μ.IsHaarMeasure],
        ∃ e : ℕ → Lp ℂ p μ, IsSchauderBasis e ∧ ∀ n : ℕ, IsCharacterElem (e n) := by
  sorry

end OMA.S_mo_313323
