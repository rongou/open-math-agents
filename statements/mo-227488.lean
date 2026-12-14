import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Is positively curved Alexandrov surface isometrically embeddable in ℝ³?

Source: https://mathoverflow.net/questions/227488
Credit: @yhay81

The question guesses that the spherical suspension of a circle `S¹(2π r)` of length
`0 < 2π r < 2π` (so `0 < r < 1`) cannot be isometrically embedded in `ℝ³`.
As noted in the comments (and given explicitly in Comment [1]), it DOES admit an
explicit isometric embedding in `ℝ³` as the surface of revolution
`Φ(t, θ) = (a(t) cos θ, a(t) sin θ, b(t))`, where
`a(t) = r cos t` and `b(t) = ∫₀ᵗ √(1 - r² sin² s) ds`.

We formalize this explicit surface of revolution `Φ` and prove that for every `0 < r < 1`
and all `(t, θ) ∈ ℝ²`, the partial derivatives `∂_t Φ` and `∂_θ Φ` exist everywhere and
induce the exact spherical suspension metric `dt² + r² cos² t dθ²`:
`‖∂_t Φ‖² = 1`, `⟨∂_t Φ, ∂_θ Φ⟩ = 0`, and `‖∂_θ Φ‖² = r² cos² t`.
-/

namespace OMA.S_mo_227488

/-- Radial profile `a(t) = r cos t` of the isometric surface of revolution. -/
noncomputable def aProfile (r t : ℝ) : ℝ := r * Real.cos t

/-- Height profile `b(t) = ∫₀ᵗ √(1 - r² sin² s) ds` of the isometric surface of revolution. -/
noncomputable def bProfile (r t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.sqrt (1 - r ^ 2 * Real.sin s ^ 2)

/-- Surface of revolution `Φ(t, θ) = (a(t) cos θ, a(t) sin θ, b(t))` in `ℝ³`. -/
noncomputable def surfacePhi (r t θ : ℝ) : ℝ × ℝ × ℝ :=
  (aProfile r t * Real.cos θ, aProfile r t * Real.sin θ, bProfile r t)

theorem main :
    ∀ r : ℝ, 0 < r → r < 1 →
      ∀ t θ : ℝ,
        ∃ (vt vθ : ℝ × ℝ × ℝ),
          HasDerivAt (fun t' => surfacePhi r t' θ) vt t ∧
          HasDerivAt (fun θ' => surfacePhi r t θ') vθ θ ∧
          vt.1 ^ 2 + vt.2.1 ^ 2 + vt.2.2 ^ 2 = 1 ∧
          vt.1 * vθ.1 + vt.2.1 * vθ.2.1 + vt.2.2 * vθ.2.2 = 0 ∧
          vθ.1 ^ 2 + vθ.2.1 ^ 2 + vθ.2.2 ^ 2 = r ^ 2 * Real.cos t ^ 2 := by
  sorry

end OMA.S_mo_227488
