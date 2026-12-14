import Mathlib

/-!
# Sudakov's minoration

Source: https://mathoverflow.net/questions/485785
Credit: @chenran818

Sudakov's minoration states that if `X₁, …, Xₙ` are jointly Gaussian random variables that are
centered and satisfy `E[(Xᵢ - Xⱼ)²] ≥ a²` for all `i ≠ j` and some `a > 0`, then
`E[max_{1 ≤ i ≤ n} Xᵢ] ≥ C a √(log n)` for some universal constant `C > 0`.

Conventions:
* A family of `n ≥ 1` jointly Gaussian real random variables on a probability space `(Ω, P)` is
  represented as a vector-valued random variable `X : Ω → (Fin n → ℝ)` with
  `ProbabilityTheory.HasGaussianLaw X P` (meaning every linear combination of its coordinates has a
  real Gaussian distribution).
* Centered means `∫ ω, X ω i ∂P = 0` for every `i : Fin n`.
* `max_{1 ≤ i ≤ n} Xᵢ` is `Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => X ω i)`.
-/

namespace OMA.S_mo_485785

open MeasureTheory ProbabilityTheory

theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (hn : 0 < n) (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
        [IsProbabilityMeasure P] (X : Ω → (Fin n → ℝ)),
        HasGaussianLaw X P →
        (∀ i : Fin n, ∫ ω, X ω i ∂P = 0) →
        ∀ a : ℝ, 0 < a →
        (∀ i j : Fin n, i ≠ j → a ^ 2 ≤ ∫ ω, (X ω i - X ω j) ^ 2 ∂P) →
        C * a * Real.sqrt (Real.log (n : ℝ)) ≤
          ∫ ω, Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n => X ω i) ∂P := by
  sorry

end OMA.S_mo_485785
