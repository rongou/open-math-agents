import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace OMA.S_mo_421680

/-!
# Area of a Normal Deformation of a Closed Surface (`mo-421680`)

Let `φ : Σ² → M³` be a two-sided immersion of a closed surface with unit normal `N` and mean
curvature `H`, and consider the normal deformation `φ_t(x) = exp_{φ(x)}(α(t) f(x) N(x))`.
In `ℝ³` (`exp_p(v) = p + v`), the induced metric determinant in principal curvature coordinates
`(κ₁, κ₂)` is exact, yielding the first variation `-∫ f H dA` and second variation
`∫ (‖∇f‖² + 2 K f²) dA`.

Even when `∫_Σ f H dA = 0`, it is **not** in general possible to choose a nontrivial scalar
reparameterization `α(t) = t β(t)` keeping `Area(φ_t)` constant: whenever the second area
variation is nonzero, `s ↦ Area(φ_s)` has a strict local extremum at `s = 0`, forcing
`α(t) = 0` locally. Concretely, on the unit sphere `S² ⊂ ℝ³` (`H ≡ 2`) with the first
spherical harmonic `f(θ, φ) = cos θ` (`∫_{S²} f H dA = 0`), the exact area for `|s| < 1` is
`Area(φ_s) = 4π (1 + (2/3) s² - (1/15) s⁴) > 4π` for all `0 < |s| < 1`.

We formalize:
1. Exact induced metric determinant and first/second variation (`HasDerivAt`) of the area
   element `J(s) = √(det G(s))` for a general normal deformation `φ_s = φ + s f N`.
2. General obstruction theorem: if `A'(0) = 0` and `A''(0) ≠ 0`, then any constant-area
   reparameterization `α(t) = t β(t)` vanishes locally (`β(t) = 0` for small `t ≠ 0`).
3. Explicit closed-surface verification on `S² ⊂ ℝ³` with `f(θ, φ) = cos θ`: vanishing
   first-variation integral `∫_0^π 2 cos θ sin θ dθ = 0`, exact partial derivatives
   (`HasDerivAt`), and exact first fundamental form determinant.
4. Exact closed-form area formula `Area(φ_s) = 4π (1 + 2/3 s² - 1/15 s⁴)` for `|s| < 1`,
   strict area increase `Area(φ_s) > Area(S²)` for `0 < |s| < 1`, and impossibility of any
   nontrivial constant-area `α(t) = t β(t)` with `|α(t)| < 1`.
-/

/-- Standard Euclidean dot product on `ℝ³`. -/
def vecDot3 (p q : Fin 3 → ℝ) : ℝ :=
  p 0 * q 0 + p 1 * q 1 + p 2 * q 2

/-- Induced metric determinant `det G(s)` of a normal deformation `φ_s = φ + s f N`
in an orthonormal principal-curvature frame `(κ₁, κ₂)` with gradient components `(f₁, f₂)`. -/
def normalDeformMetricDet (κ₁ κ₂ f f₁ f₂ s : ℝ) : ℝ :=
  ((1 - s * f * κ₁) ^ 2 + s ^ 2 * f₁ ^ 2) * ((1 - s * f * κ₂) ^ 2 + s ^ 2 * f₂ ^ 2) -
    (s ^ 2 * f₁ * f₂) ^ 2

/-- Induced area element `J(s) = √(det G(s))` of a normal deformation `φ_s = φ + s f N`. -/
noncomputable def normalAreaElement (κ₁ κ₂ f f₁ f₂ s : ℝ) : ℝ :=
  Real.sqrt (normalDeformMetricDet κ₁ κ₂ f f₁ f₂ s)

/-- Explicit normal deformation `φ_s(θ, φ) = (1 + s cos θ) n(θ, φ)` of the unit sphere `S² ⊂ ℝ³`
along the first spherical harmonic `f(θ, φ) = cos θ`. -/
noncomputable def sphereDeform (s θ φ : ℝ) : Fin 3 → ℝ :=
  ![(1 + s * Real.cos θ) * Real.sin θ * Real.cos φ,
    (1 + s * Real.cos θ) * Real.sin θ * Real.sin φ,
    (1 + s * Real.cos θ) * Real.cos θ]

/-- Partial derivative `∂_θ φ_s(θ, φ)` of the deformed unit sphere. -/
noncomputable def sphereDeformDθ (s θ φ : ℝ) : Fin 3 → ℝ :=
  ![((1 + s * Real.cos θ) * Real.cos θ - s * Real.sin θ ^ 2) * Real.cos φ,
    ((1 + s * Real.cos θ) * Real.cos θ - s * Real.sin θ ^ 2) * Real.sin φ,
    -(1 + 2 * s * Real.cos θ) * Real.sin θ]

/-- Partial derivative `∂_φ φ_s(θ, φ)` of the deformed unit sphere. -/
noncomputable def sphereDeformDφ (s θ φ : ℝ) : Fin 3 → ℝ :=
  ![-((1 + s * Real.cos θ) * Real.sin θ * Real.sin φ),
    (1 + s * Real.cos θ) * Real.sin θ * Real.cos φ,
    0]

/-- Total Riemannian area of the deformed unit sphere `φ_s(S²)` for `|s| < 1`. -/
noncomputable def sphereDeformArea (s : ℝ) : ℝ :=
  2 * Real.pi * ∫ θ in (0 : ℝ)..Real.pi,
    (1 + s * Real.cos θ) * Real.sqrt (1 + 2 * s * Real.cos θ + s ^ 2) * Real.sin θ

theorem main :
    -- (1) Exact induced metric determinant and first/second variation of the area element
    (∀ (κ₁ κ₂ f f₁ f₂ : ℝ),
      (∀ s : ℝ, normalDeformMetricDet κ₁ κ₂ f f₁ f₂ s =
        (1 - s * f * κ₁) ^ 2 * (1 - s * f * κ₂) ^ 2 +
        s ^ 2 * f₁ ^ 2 * (1 - s * f * κ₂) ^ 2 +
        s ^ 2 * f₂ ^ 2 * (1 - s * f * κ₁) ^ 2) ∧
      HasDerivAt (normalAreaElement κ₁ κ₂ f f₁ f₂) (-(f * (κ₁ + κ₂))) 0 ∧
      ∃ (J' : ℝ → ℝ) (δ : ℝ), 0 < δ ∧
        (∀ s : ℝ, |s| < δ → HasDerivAt (normalAreaElement κ₁ κ₂ f f₁ f₂) (J' s) s) ∧
        HasDerivAt J' (f₁ ^ 2 + f₂ ^ 2 + 2 * κ₁ * κ₂ * f ^ 2) 0) ∧
    -- (2) General second-variation obstruction to nontrivial constant-area `α(t) = t β(t)`
    (∀ (A A' : ℝ → ℝ) (c : ℝ),
      (∀ s : ℝ, HasDerivAt A (A' s) s) →
      A' 0 = 0 → c ≠ 0 → HasDerivAt A' c 0 →
      ∃ η : ℝ, 0 < η ∧
        (∀ s : ℝ, |s| < η → s ≠ 0 → A s ≠ A 0) ∧
        (∀ (β : ℝ → ℝ) (t : ℝ), |t * β t| < η → A (t * β t) = A 0 → t ≠ 0 → β t = 0)) ∧
    -- (3) Explicit S² counterexample: zero mean-curvature integral, exact derivatives & metric det
    ((∫ θ in (0 : ℝ)..Real.pi, 2 * Real.cos θ * Real.sin θ) = 0 ∧
      ∀ (s θ φ : ℝ),
        (∀ i : Fin 3, HasDerivAt (fun θ' => sphereDeform s θ' φ i) (sphereDeformDθ s θ φ i) θ) ∧
        (∀ i : Fin 3, HasDerivAt (fun φ' => sphereDeform s θ φ' i) (sphereDeformDφ s θ φ i) φ) ∧
        vecDot3 (sphereDeformDθ s θ φ) (sphereDeformDθ s θ φ) *
          vecDot3 (sphereDeformDφ s θ φ) (sphereDeformDφ s θ φ) -
          vecDot3 (sphereDeformDθ s θ φ) (sphereDeformDφ s θ φ) ^ 2 =
          (1 + s * Real.cos θ) ^ 2 * (1 + 2 * s * Real.cos θ + s ^ 2) * Real.sin θ ^ 2) ∧
    -- (4) Exact closed-form area formula on S² and non-existence of nontrivial constant-area α(t)
    ((∀ s : ℝ, |s| < 1 →
        sphereDeformArea s = 4 * Real.pi * (1 + (2 / 3) * s ^ 2 - (1 / 15) * s ^ 4)) ∧
      (∀ s : ℝ, |s| < 1 → s ≠ 0 → sphereDeformArea 0 < sphereDeformArea s) ∧
      (∀ (β : ℝ → ℝ) (t : ℝ), |t * β t| < 1 →
        sphereDeformArea (t * β t) = sphereDeformArea 0 → t ≠ 0 → β t = 0)) := by
  sorry

end OMA.S_mo_421680
