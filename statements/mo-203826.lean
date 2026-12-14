import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Recognizing Schwartz regular distributions (Saks continuity criterion)
Source: https://mathoverflow.net/questions/203826
Credit: @yhay81

As explained in the answer (Saks's characterization of regular distributions),
a regular distribution represented by a locally integrable function `f ∈ L^1`
sends every uniformly bounded sequence `(φ_n)` of test functions supported on a
compact interval with `‖φ_n‖_{L^1} → 0` to `0`, whereas singular distributions
such as the Dirac delta `δ_0` fail this criterion.
We prove:
1. (Saks continuity for `L^1` functions) On any measure space `(α, μ)`, if
   `f : α → ℝ` is `Integrable f μ`, and `φ : ℕ → α → ℝ` is a sequence of
   integrable functions uniformly bounded by `M` (`∀ n x, |φ n x| ≤ M`) with
   `∫ x, |φ n x| ∂μ → 0`, then `∫ x, f x * φ n x ∂μ → 0`.
2. (Failure for `δ_0`) There exists a sequence of continuous functions
   `φ : ℕ → ℝ → ℝ` supported in `[-1, 1]` with `∀ n x, |φ n x| ≤ 1`,
   `∫ x, |φ n x| ∂volume → 0`, and `φ n 0 = 1` for all `n` (hence `δ_0` cannot
   be represented by any `f ∈ L^1(ℝ)`).
-/
namespace OMA.S_mo_203826

open MeasureTheory Filter Topology

theorem main :
    (∀ (α : Type) [MeasurableSpace α] (μ : Measure α) (f : α → ℝ),
      Integrable f μ →
      ∀ (φ : ℕ → α → ℝ) (M : ℝ),
        (∀ n, Integrable (φ n) μ) →
        (∀ n x, |φ n x| ≤ M) →
        Tendsto (fun n => ∫ x, |φ n x| ∂μ) atTop (nhds 0) →
        Tendsto (fun n => ∫ x, f x * φ n x ∂μ) atTop (nhds 0)) ∧
    (∃ φ : ℕ → ℝ → ℝ,
      (∀ n, Continuous (φ n)) ∧
      (∀ n, Integrable (φ n) volume) ∧
      (∀ n x, x ∉ Set.Icc (-1 : ℝ) 1 → φ n x = 0) ∧
      (∀ n x, |φ n x| ≤ 1) ∧
      (∀ n, φ n 0 = 1) ∧
      Tendsto (fun n => ∫ x, |φ n x| ∂volume) atTop (nhds 0)) := by
  sorry

end OMA.S_mo_203826
