import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Interpolation of Sobolev/Besov spaces in the limiting case `q = ∞`

Source: https://mathoverflow.net/questions/413955
Credit: @yhay81

For an embedded Banach couple `A₁ ↪ A₀` (in the question, `W¹_{p₁}(0, 1) ↪ L_{p₀}(0, 1)`),
the key real-interpolation embedding needed in the question and its comments is
`(A₀, A₁)_{θ, ∞} ↪ (A₀, A₁)_{θ - ε, q}` for all `0 < ε < θ < 1` and `1 ≤ q < ∞`.

In terms of Peetre's `K`-functional `t ↦ K(t, a)` (which satisfies `0 ≤ K(t, a) ≤ ‖a‖_{A₀}`
and `K(t, a) ≤ M t^θ` for `a ∈ (A₀, A₁)_{θ, ∞}`), we prove that
`t ↦ (t^{-(θ - ε)} K(t, a))^q / t` is integrable on `(0, ∞)` and satisfies the explicit
norm bound
`∫_{t ∈ (0, ∞)} (t^{-(θ - ε)} K(t, a))^q / t dt ≤ M^q / (ε q) + A^q / ((θ - ε) q)`.
-/

open MeasureTheory

namespace OMA.S_mo_413955

/-- Real-interpolation embedding `(A₀, A₁)_{θ, ∞} ↪ (A₀, A₁)_{θ - ε, q}` for an
embedded Banach couple, expressed via Peetre's `K`-functional. -/
theorem main :
    ∀ (K : ℝ → ℝ) (θ ε q M A : ℝ),
      0 < ε →
      ε < θ →
      θ < 1 →
      1 ≤ q →
      0 ≤ M →
      0 ≤ A →
      Measurable K →
      (∀ t : ℝ, 0 < t → 0 ≤ K t) →
      (∀ t : ℝ, 0 < t → K t ≤ M * t ^ θ) →
      (∀ t : ℝ, 0 < t → K t ≤ A) →
      IntegrableOn (fun t : ℝ => (t ^ (-(θ - ε)) * K t) ^ q / t) (Set.Ioi (0 : ℝ)) ∧
      ∫ t in Set.Ioi (0 : ℝ), (t ^ (-(θ - ε)) * K t) ^ q / t ≤
        M ^ q / (ε * q) + A ^ q / ((θ - ε) * q) := by
  sorry

end OMA.S_mo_413955
