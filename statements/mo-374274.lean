import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # A locally normal 1-current that is not normal: integration over an oriented line ℝ
Source: https://mathoverflow.net/questions/374274

The question asks to construct a locally normal current (in Federer's sense:
both `T` and `∂T` are representable by integration) that is not normal
(fails to have compact support). As noted in the comment, integration over an
oriented `m`-dimensional plane `P ⊂ ℝ^n` is such an example.

For `m = 1` (`P = ℝ`), we formalize the 1-current `T(φ) = ∫ x : ℝ, φ x` and prove:
(1) `T` is locally representable by integration (locally finite mass): for any
    `R ≥ 0`, `M ≥ 0`, and continuous `φ : ℝ → ℝ` supported in `[-R, R]` with
    `∀ x, |φ x| ≤ M`, `|∫ x : ℝ, φ x| ≤ 2 * R * M`;
(2) `∂T = 0` (hence `∂T` is representable by integration): for every `C¹`
    compactly supported `f : ℝ → ℝ` (`Differentiable ℝ f`, `Continuous (deriv f)`,
    vanishing for `|x| ≥ R` with `R > 0`), `∫ x : ℝ, deriv f x = 0`;
(3) `T` does not have compact support (hence is not normal): for every compact
    set `K : Set ℝ`, there is a continuous compactly supported `φ : ℝ → ℝ`
    vanishing on `K` with `∫ x : ℝ, φ x ≠ 0`.

Credit: @yhay81
-/

namespace OMA.S_mo_374274

open MeasureTheory

theorem main :
    (∀ (R M : ℝ), 0 ≤ R → 0 ≤ M →
      ∀ (φ : ℝ → ℝ), Continuous φ →
        (∀ x : ℝ, R < |x| → φ x = 0) →
        (∀ x : ℝ, |φ x| ≤ M) →
        |∫ x : ℝ, φ x| ≤ 2 * R * M) ∧
    (∀ (R : ℝ), 0 < R →
      ∀ (f : ℝ → ℝ), Differentiable ℝ f → Continuous (deriv f) →
        (∀ x : ℝ, R ≤ |x| → f x = 0) →
        ∫ x : ℝ, deriv f x = 0) ∧
    (∀ (K : Set ℝ), IsCompact K →
      ∃ (φ : ℝ → ℝ), Continuous φ ∧
        (∃ R : ℝ, ∀ x : ℝ, R < |x| → φ x = 0) ∧
        (∀ x ∈ K, φ x = 0) ∧
        (∫ x : ℝ, φ x) ≠ 0) := by
  sorry

end OMA.S_mo_374274
