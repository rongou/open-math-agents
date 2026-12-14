import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Divergence of Lorentz `L^{p, q}` quasinorms as `p → ∞` for nonzero functions

Source: https://mathoverflow.net/questions/464374 (question body).
Credit: @yhay81

The question recalls that on a measure space `(X, μ)`, for `0 < p, q < ∞`, the Lorentz
functional is
`‖f‖_{L^{p,q}(μ)} := p^(1/q) * (∫_0^∞ t^(q-1) * μ(|f| > t)^(q/p) dt)^(1/q)`,
and notes that `L^{∞, q}` is conventionally defined as `{0}` because
`lim_{p → ∞} ‖f‖_{L^{p,q}} = +∞` whenever `0 < q < ∞` and `f ≠ 0` (not almost everywhere zero).

Here we formalize this divergence for any measurable space `(X, μ)`, any `q : ℝ` with
`0 < q`, and any function `f : X → ℝ` with `¬ (f =ᵐ[μ] 0)`: the `ENNReal`-valued Lorentz
functional `lorentzNorm μ f p q` tends to `⊤` as `p → ∞` (`Filter.atTop`).

Not stated here: the main question asking for an alternative definition of endpoint
Lorentz spaces `L^{∞, q}(ℝ^n)` compatible with real interpolation.
-/

namespace OMA.S_mo_464374

open MeasureTheory

/-- The `ENNReal`-valued Lorentz `L^{p, q}(μ)` quasinorm functional. -/
noncomputable def lorentzNorm {X : Type} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (p q : ℝ) : ENNReal :=
  ENNReal.ofReal (p ^ (1 / q)) *
    (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q - 1)) * (μ {x | t < |f x|}) ^ (q / p)) ^
      (1 / q)

theorem main : ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (q : ℝ),
    0 < q →
    ∀ f : X → ℝ, ¬ (f =ᵐ[μ] 0) →
      Filter.Tendsto (fun p : ℝ => lorentzNorm μ f p q) Filter.atTop (nhds ⊤) := by
  sorry

end OMA.S_mo_464374
