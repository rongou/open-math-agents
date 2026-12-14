import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# MathOverflow 344331: Sum of inverses of zeros of L-functions

For a completed `L`-function `Λ(s)` satisfying the functional equation
`Λ(k - s) = ω * starRingEnd ℂ (Λ (starRingEnd ℂ s))` (`ω ≠ 0`, `k : ℝ`) with Hadamard product
`Λ(s) = a * exp(b * s) * ∏_ρ (1 - s / ρ) * exp(s / ρ)` and symmetric product
`Λ(s) = a * exp(c * s) * ∏_ρ (1 - s / ρ)` (limit over `|Im ρ| ≤ T`, so `c = b + ∑_ρ 1/ρ`),
we formalize all three claims of MO 344331:
1. **Hadamard-to-symmetric product identity and logarithmic derivative**:
   `hadamardTrunc a b F s = truncLambda a (b + ∑ ρ ∈ F, ρ⁻¹) F s`, and
   `HasDerivAt (truncLambda a c F) (truncLambda a c F s * logDerivSum c F s) s`.
2. **Claim 1 (`c` is always purely imaginary)**:
   - For every finite set `F` invariant under the functional-equation reflection
     `ρ ↦ k - conj ρ`, `conj (logDerivSum c F (conj s)) + logDerivSum c F (k - s) = 2 * c.re`.
   - For any function `Λ` satisfying `Λ (k - z) = ω * conj (Λ (conj z))` whose logarithmic
     derivative is the limit of `logDerivSum c (F n)` along reflection-invariant truncations
     `F n`, necessarily `c.re = 0`.
3. **Claim 2 (`c = 0` when the imaginary part of `Λ'/Λ(σ)` vanishes as `σ → +∞`)**:
   - `Im (logDerivSum c F σ) → c.im` as `σ → +∞`, so combining `c.re = 0` with
     `Im (logDerivSum c F σ) → 0` yields `c = 0`.
4. **Claim 3 (Nonzero purely imaginary `c` preserving the functional equation)**:
   - Multiplying any functional-equation solution `Λ` by `exp(I * θ * z)` preserves the
     functional equation with unit-norm twist `ω₁ = exp(I * θ * k) * ω` (`‖ω₁‖ = ‖ω‖`),
     and `truncLambda 1 (I * θ) ∅` gives an explicit solution with `c = I * θ ≠ 0`, `c.re = 0`.
-/

namespace OMA.S_mo_344331

/-- Truncated symmetric product `a * exp(c * s) * ∏ ρ ∈ F, (1 - s / ρ)`. -/
noncomputable def truncLambda (a c : ℂ) (F : Finset ℂ) (s : ℂ) : ℂ :=
  a * Complex.exp (c * s) * ∏ ρ ∈ F, (1 - s / ρ)

/-- Truncated Hadamard-Weierstrass product `a * exp(b * s) * ∏ ρ ∈ F, (1 - s / ρ) * exp(s / ρ)`. -/
noncomputable def hadamardTrunc (a b : ℂ) (F : Finset ℂ) (s : ℂ) : ℂ :=
  a * Complex.exp (b * s) * ∏ ρ ∈ F, ((1 - s / ρ) * Complex.exp (s / ρ))

/-- Truncated logarithmic derivative `c + ∑ ρ ∈ F, (s - ρ)⁻¹`. -/
noncomputable def logDerivSum (c : ℂ) (F : Finset ℂ) (s : ℂ) : ℂ :=
  c + ∑ ρ ∈ F, (s - ρ)⁻¹

theorem main :
    ((∀ (a b : ℂ) (F : Finset ℂ) (s : ℂ),
        hadamardTrunc a b F s = truncLambda a (b + ∑ ρ ∈ F, ρ⁻¹) F s) ∧
      (∀ (a c : ℂ) (F : Finset ℂ) (s : ℂ),
        (∀ ρ ∈ F, ρ ≠ 0) → (∀ ρ ∈ F, s ≠ ρ) →
        HasDerivAt (truncLambda a c F) (truncLambda a c F s * logDerivSum c F s) s)) ∧
    ((∀ (k : ℝ) (c : ℂ) (F : Finset ℂ) (s : ℂ),
        (∀ ρ ∈ F, (k : ℂ) - starRingEnd ℂ ρ ∈ F) →
        starRingEnd ℂ (logDerivSum c F (starRingEnd ℂ s)) + logDerivSum c F ((k : ℂ) - s) =
          (2 * c.re : ℂ)) ∧
      (∀ (Λ : ℂ → ℂ) (k : ℝ) (ω c s L₁ L₂ : ℂ) (F : ℕ → Finset ℂ),
        ω ≠ 0 → Λ (starRingEnd ℂ s) ≠ 0 →
        (∀ z : ℂ, Λ ((k : ℂ) - z) = ω * starRingEnd ℂ (Λ (starRingEnd ℂ z))) →
        HasDerivAt Λ L₁ (starRingEnd ℂ s) →
        HasDerivAt Λ L₂ ((k : ℂ) - s) →
        (∀ n ρ, ρ ∈ F n → (k : ℂ) - starRingEnd ℂ ρ ∈ F n) →
        Filter.Tendsto (fun n => logDerivSum c (F n) (starRingEnd ℂ s)) Filter.atTop
          (nhds (L₁ / Λ (starRingEnd ℂ s))) →
        Filter.Tendsto (fun n => logDerivSum c (F n) ((k : ℂ) - s)) Filter.atTop
          (nhds (L₂ / Λ ((k : ℂ) - s))) →
        c.re = 0)) ∧
    ((∀ (c : ℂ) (F : Finset ℂ),
        Filter.Tendsto (fun σ : ℝ => (logDerivSum c F (σ : ℂ)).im) Filter.atTop (nhds c.im)) ∧
      (∀ (c : ℂ) (F : Finset ℂ),
        c.re = 0 →
        Filter.Tendsto (fun σ : ℝ => (logDerivSum c F (σ : ℂ)).im) Filter.atTop (nhds 0) →
        c = 0)) ∧
    ((∀ (Λ : ℂ → ℂ) (k θ : ℝ) (ω : ℂ),
        (∀ z : ℂ, Λ ((k : ℂ) - z) = ω * starRingEnd ℂ (Λ (starRingEnd ℂ z))) →
        let Λ₁ : ℂ → ℂ := fun z => Complex.exp (Complex.I * (θ : ℂ) * z) * Λ z
        let ω₁ : ℂ := Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ)) * ω
        (∀ z : ℂ, Λ₁ ((k : ℂ) - z) = ω₁ * starRingEnd ℂ (Λ₁ (starRingEnd ℂ z))) ∧
        ‖ω₁‖ = ‖ω‖) ∧
      (∀ (k θ : ℝ), θ ≠ 0 →
        let c : ℂ := Complex.I * (θ : ℂ)
        c.re = 0 ∧ c ≠ 0 ∧
        ∀ z : ℂ, truncLambda 1 c ∅ ((k : ℂ) - z) =
          Complex.exp (c * (k : ℂ)) * starRingEnd ℂ (truncLambda 1 c ∅ (starRingEnd ℂ z)))) := by
  sorry

end OMA.S_mo_344331
