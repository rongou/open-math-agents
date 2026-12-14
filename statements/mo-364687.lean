import Mathlib

/-!
# Vector-valued interpolation for sublinear operators (mo-364687)

Source: https://mathoverflow.net/questions/364687
Credit: @chenran818

Grafakos (*Classical Fourier Analysis*, Exercise 4.5.2) states the vector-valued Riesz–Thorin
interpolation theorem for linear operators mapping `L^{p₀}(ℝⁿ, ℓ^{r₀}) → L^{q₀}(ℝⁿ, ℓ^{s₀})` and
`L^{p₁}(ℝⁿ, ℓ^{r₁}) → L^{q₁}(ℝⁿ, ℓ^{s₁})`. MathOverflow 364687 asks whether linearity can be
weakened to coordinatewise sublinear operators `T : {fⱼ}_{j ∈ ℕ} ↦ {M fⱼ}_{j ∈ ℕ}`, where `M` is
a sublinear operator.

The answer is **yes**, with the sharp Riesz–Thorin norm bound `A₀ ^ (1 - θ) * A₁ ^ θ`:
1. **All endpoints `1 ≤ p₀, q₀, p₁, q₁, r₀, s₀, r₁, s₁ ≤ ∞` on finitely supported sequences of
   simple functions**: For any measure space `(X, μ)`, any `σ`-finite measure space `(Y, ν)`
   (in particular `X = Y = ℝⁿ` with Lebesgue measure), and any measurable sublinear operator
   `M : (X → ℂ) → (Y → ℂ)`, if `{fⱼ} ↦ {M fⱼ}` has mixed-norm bounds `A₀` and `A₁` from
   `L^{p₀}(μ; ℓ^{r₀}) → L^{q₀}(ν; ℓ^{s₀})` and `L^{p₁}(μ; ℓ^{r₁}) → L^{q₁}(ν; ℓ^{s₁})` on
   finitely supported sequences of simple functions, then it satisfies the interpolated bound
   `A₀ ^ (1 - θ) * A₁ ^ θ` from `L^p(μ; ℓ^r)` to `L^q(ν; ℓ^s)` on all such sequences.
2. **Extension to all measurable sequences in `L^{p₀}(μ; ℓ^{r₀}) ∩ L^{p₁}(μ; ℓ^{r₁})`**:
   When `p₀, p₁, r₀, r₁ < ∞` (allowing arbitrary `1 ≤ q₀, q₁, s₀, s₁ ≤ ∞`), if the two endpoint
   bounds hold for all measurable sequences, then the interpolated bound
   `A₀ ^ (1 - θ) * A₁ ^ θ` holds for every measurable sequence `f` with finite endpoint norms.

Conventions:
* Following Grafakos (*Classical Fourier Analysis*, Def. 1.4.18), a sublinear operator `M`
  satisfies subadditivity `‖M (f + g) y‖ ≤ ‖M f y‖ + ‖M g y‖` and absolute homogeneity
  `‖M (fun x => c * f x) y‖ = ‖c‖ * ‖M f y‖` for all `c : ℂ` and `y : Y`.
* Mixed norms `‖g‖_{L^q(ν; ℓ^s)}` are formalized directly in `ℝ≥0∞` via `ellNorm` and `mixedNorm`,
  handling both finite exponents and `∞` uniformly.
-/

namespace OMA.S_mo_364687

open MeasureTheory
open scoped ENNReal

/-- The `ℓ^s` norm of a sequence `v : ℕ → ℂ` for `s ∈ [1, ∞]`, taking values in `ℝ≥0∞`. -/
noncomputable def ellNorm (s : ℝ≥0∞) (v : ℕ → ℂ) : ℝ≥0∞ :=
  if s = ⊤ then ⨆ j : ℕ, ‖v j‖ₑ
  else (∑' j : ℕ, ‖v j‖ₑ ^ s.toReal) ^ (1 / s.toReal)

/-- The mixed `L^q(μ; ℓ^s)` norm of a sequence of functions `g : ℕ → X → ℂ`, in `ℝ≥0∞`. -/
noncomputable def mixedNorm {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (q s : ℝ≥0∞) (g : ℕ → X → ℂ) : ℝ≥0∞ :=
  if q = ⊤ then essSup (fun x => ellNorm s (fun j => g j x)) μ
  else (∫⁻ x, (ellNorm s (fun j => g j x)) ^ q.toReal ∂μ) ^ (1 / q.toReal)

/-- Interpolation exponent relation `1/p = (1 - θ)/p₀ + θ/p₁` in `ℝ≥0∞` (with `⊤⁻¹ = 0`). -/
def IsInterpExp (θ : ℝ) (p₀ p₁ p : ℝ≥0∞) : Prop :=
  p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹

/-- A sublinear operator `M : (X → ℂ) → (Y → ℂ)` preserving measurability. -/
def IsSublinear {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (M : (X → ℂ) → (Y → ℂ)) : Prop :=
  (∀ f g y, ‖M (f + g) y‖ ≤ ‖M f y‖ + ‖M g y‖) ∧
  (∀ (c : ℂ) f y, ‖M (fun x => c * f x) y‖ = ‖c‖ * ‖M f y‖) ∧
  (∀ f, Measurable f → Measurable (M f))

/-- A finitely supported sequence of simple functions with finite-measure support. -/
def IsFiniteSimpleSeq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : ℕ → X → ℂ) : Prop :=
  (∃ N : ℕ, ∀ j, N ≤ j → f j = 0) ∧
  (∀ j, Measurable (f j) ∧ (Set.range (f j)).Finite ∧ μ (Function.support (f j)) < ⊤)

theorem main :
    -- (1) Full endpoint range 1 ≤ p₀, q₀, p₁, q₁, r₀, s₀, r₁, s₁ ≤ ∞ on finite simple sequences.
    (∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
      (μ : Measure X) (ν : Measure Y) [SigmaFinite ν]
      (p₀ q₀ p₁ q₁ r₀ s₀ r₁ s₁ p q r s : ℝ≥0∞)
      (θ : ℝ) (_hθ0 : 0 < θ) (_hθ1 : θ < 1)
      (_hp₀ : 1 ≤ p₀) (_hq₀ : 1 ≤ q₀) (_hp₁ : 1 ≤ p₁) (_hq₁ : 1 ≤ q₁)
      (_hr₀ : 1 ≤ r₀) (_hs₀ : 1 ≤ s₀) (_hr₁ : 1 ≤ r₁) (_hs₁ : 1 ≤ s₁)
      (_hp : IsInterpExp θ p₀ p₁ p) (_hq : IsInterpExp θ q₀ q₁ q)
      (_hr : IsInterpExp θ r₀ r₁ r) (_hs : IsInterpExp θ s₀ s₁ s)
      (A₀ A₁ : ℝ) (_hA₀ : 0 ≤ A₀) (_hA₁ : 0 ≤ A₁)
      (M : (X → ℂ) → (Y → ℂ)) (_hM : IsSublinear M),
      (∀ f, IsFiniteSimpleSeq μ f →
        mixedNorm ν q₀ s₀ (fun j => M (f j)) ≤ ENNReal.ofReal A₀ * mixedNorm μ p₀ r₀ f) →
      (∀ f, IsFiniteSimpleSeq μ f →
        mixedNorm ν q₁ s₁ (fun j => M (f j)) ≤ ENNReal.ofReal A₁ * mixedNorm μ p₁ r₁ f) →
      ∀ f, IsFiniteSimpleSeq μ f →
        mixedNorm ν q s (fun j => M (f j)) ≤
          ENNReal.ofReal (A₀ ^ (1 - θ) * A₁ ^ θ) * mixedNorm μ p r f) ∧
    -- (2) Extension to all measurable sequences in L^{p₀}(μ; ℓ^{r₀}) ∩ L^{p₁}(μ; ℓ^{r₁})
    --     for finite input exponents p₀, p₁, r₀, r₁ < ∞.
    (∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
      (μ : Measure X) (ν : Measure Y) [SigmaFinite ν]
      (p₀ q₀ p₁ q₁ r₀ s₀ r₁ s₁ p q r s : ℝ≥0∞)
      (θ : ℝ) (_hθ0 : 0 < θ) (_hθ1 : θ < 1)
      (_hp₀ : 1 ≤ p₀) (_hq₀ : 1 ≤ q₀) (_hp₁ : 1 ≤ p₁) (_hq₁ : 1 ≤ q₁)
      (_hr₀ : 1 ≤ r₀) (_hs₀ : 1 ≤ s₀) (_hr₁ : 1 ≤ r₁) (_hs₁ : 1 ≤ s₁)
      (_hp₀_top : p₀ ≠ ⊤) (_hp₁_top : p₁ ≠ ⊤) (_hr₀_top : r₀ ≠ ⊤) (_hr₁_top : r₁ ≠ ⊤)
      (_hp : IsInterpExp θ p₀ p₁ p) (_hq : IsInterpExp θ q₀ q₁ q)
      (_hr : IsInterpExp θ r₀ r₁ r) (_hs : IsInterpExp θ s₀ s₁ s)
      (A₀ A₁ : ℝ) (_hA₀ : 0 ≤ A₀) (_hA₁ : 0 ≤ A₁)
      (M : (X → ℂ) → (Y → ℂ)) (_hM : IsSublinear M),
      (∀ f, (∀ j, Measurable (f j)) →
        mixedNorm ν q₀ s₀ (fun j => M (f j)) ≤ ENNReal.ofReal A₀ * mixedNorm μ p₀ r₀ f) →
      (∀ f, (∀ j, Measurable (f j)) →
        mixedNorm ν q₁ s₁ (fun j => M (f j)) ≤ ENNReal.ofReal A₁ * mixedNorm μ p₁ r₁ f) →
      ∀ f, (∀ j, Measurable (f j)) →
        mixedNorm μ p₀ r₀ f < ⊤ → mixedNorm μ p₁ r₁ f < ⊤ →
        mixedNorm ν q s (fun j => M (f j)) ≤
          ENNReal.ofReal (A₀ ^ (1 - θ) * A₁ ^ θ) * mixedNorm μ p r f) := by
  sorry

end OMA.S_mo_364687
