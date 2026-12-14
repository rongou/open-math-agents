import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Gauge invariance of abelian Yang-Mills field strength

Source: https://mathoverflow.net/questions/422802
Credit: @yhay81

The question and accepted answer discuss gauge invariance of abelian Yang-Mills
theory under gauge transformations `A ↦ A + dχ`, where the field strength is the
2-form `F_{μν}(A) = ∂_μ A_ν - ∂_ν A_μ`.

We formalize the partial derivative `partialD`, the abelian field strength
`fieldStrength A μ ν x = ∂_μ A_ν(x) - ∂_ν A_μ(x)`, and the gauge transformation
`gaugeTransform A χ μ x = A_μ(x) + ∂_μ χ(x)` on `ℝ^d = Fin d → ℝ`, and prove:
1. **Gauge invariance**: for any `C¹` gauge field `A` and any `C²` gauge parameter `χ`,
   `fieldStrength (gaugeTransform A χ) μ ν x = fieldStrength A μ ν x` for all `μ, ν, x`.
2. **Antisymmetry**: `fieldStrength A ν μ x = -fieldStrength A μ ν x`.
-/

namespace OMA.S_mo_422802

/-- Partial derivative `∂_μ f(x)` along the `μ`-th coordinate basis vector in `ℝ^d`. -/
noncomputable def partialD {d : ℕ} (μ : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single μ 1)

/-- Abelian Yang-Mills field strength `F_{μν}(A)(x) = ∂_μ A_ν(x) - ∂_ν A_μ(x)`. -/
noncomputable def fieldStrength {d : ℕ} (A : Fin d → (Fin d → ℝ) → ℝ)
    (μ ν : Fin d) (x : Fin d → ℝ) : ℝ :=
  partialD μ (A ν) x - partialD ν (A μ) x

/-- Abelian gauge transformation `(A + dχ)_μ(x) = A_μ(x) + ∂_μ χ(x)`. -/
noncomputable def gaugeTransform {d : ℕ} (A : Fin d → (Fin d → ℝ) → ℝ)
    (χ : (Fin d → ℝ) → ℝ) (μ : Fin d) (x : Fin d → ℝ) : ℝ :=
  A μ x + partialD μ χ x

theorem main :
    ∀ (d : ℕ) (A : Fin d → (Fin d → ℝ) → ℝ) (χ : (Fin d → ℝ) → ℝ),
      (∀ μ : Fin d, ContDiff ℝ 1 (A μ)) →
      ContDiff ℝ 2 χ →
      ∀ (μ ν : Fin d) (x : Fin d → ℝ),
        fieldStrength (gaugeTransform A χ) μ ν x = fieldStrength A μ ν x ∧
        fieldStrength A ν μ x = -fieldStrength A μ ν x := by
  sorry

end OMA.S_mo_422802
