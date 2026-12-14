import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# In which sense does the quadratic variation depend on the considered filtration?

Source: https://mathoverflow.net/questions/252872
Credit: @yhay81

The question asks whether the quadratic variation `⟨X⟩` of a martingale `X` depends
on the choice of filtration `ℱ` vs. `𝒢`. As noted in the comment (citing Revuz-Yor
and Protter), the quadratic variation is realized pathwise as the limit of sums of
squared increments `∑ (X_{k+1} - X_k)² = X_n² - X_0² - 2 ∑ X_k (X_{k+1} - X_k)`,
which does not depend on the filtration.

We prove the discrete-time counterpart:
1. Pathwise Protter/Itô identity in any commutative ring `R`:
   `X n ^ 2 - X 0 ^ 2 = 2 * ∑_{k < n} X k * (X (k + 1) - X k) + ∑_{k < n} (X (k + 1) - X k) ^ 2`.
2. Filtration-independent expectation identity on any measure space `(Ω, μ)`:
   whenever `X : ℕ → Ω → ℝ` has square-integrable values and orthogonal martingale
   increments `∫ ω, X k ω * (X (k + 1) ω - X k ω) ∂μ = 0` (which holds in any
   filtration for which `X` is a square-integrable martingale), the expected discrete
   quadratic variation equals `∫ ω, ((X n ω) ^ 2 - (X 0 ω) ^ 2) ∂μ`, independent of
   the filtration.
-/

open MeasureTheory

namespace OMA.S_mo_252872

/-- Discrete pathwise Protter/Itô identity and filtration-independent expectation of
discrete quadratic variation for orthogonal martingale increments. -/
theorem main :
    (∀ {R : Type*} [CommRing R] (X : ℕ → R) (n : ℕ),
      X n ^ 2 - X 0 ^ 2 =
        2 * ∑ k ∈ Finset.range n, X k * (X (k + 1) - X k) +
          ∑ k ∈ Finset.range n, (X (k + 1) - X k) ^ 2) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ),
      (∀ k : ℕ, Integrable (fun ω => (X k ω) ^ 2) μ) →
      (∀ k : ℕ, Integrable (fun ω => X k ω * (X (k + 1) ω - X k ω)) μ) →
      (∀ k : ℕ, Integrable (fun ω => (X (k + 1) ω - X k ω) ^ 2) μ) →
      (∀ k : ℕ, ∫ ω, X k ω * (X (k + 1) ω - X k ω) ∂μ = 0) →
      ∫ ω, (∑ k ∈ Finset.range n, (X (k + 1) ω - X k ω) ^ 2) ∂μ =
        ∫ ω, ((X n ω) ^ 2 - (X 0 ω) ^ 2) ∂μ) := by
  sorry

end OMA.S_mo_252872
