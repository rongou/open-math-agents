import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Parseval identity and large-spectrum upper bound on `𝔽_3^n`

Source: https://mathoverflow.net/questions/201269 (question body).

In discussing the Bateman-Katz cap-set argument on `𝔽_3^n`, the question defines for a set
`A ⊆ 𝔽_3^n` of density `α = |A| / 3^n` the large spectrum
`Δ = {γ | |Â(γ)| ≥ c α^2}` and notes that Plancherel/Parseval gives the upper bound
`|Δ| ≤ (c^2 α^3)⁻¹` (which for `α = n^{-1-ε}` gives `|Δ| ≪ n^{3+3ε}`).

Here we formalize both Parseval's identity and the resulting large-spectrum bound for any
`n : ℕ`, subset `A : Finset (Fin n → ZMod 3)` of density `α = (A.card : ℝ) / 3^n > 0`, and
threshold `c > 0`, with normalized Fourier coefficients
`fHat A γ = (3^n : ℂ)⁻¹ * ∑ x ∈ A, ∏ i : Fin n, exp(2πi/3) ^ (γ i * x i).val`:
1. Parseval's identity: `∑ γ : Fin n → ZMod 3, ‖fHat A γ‖ ^ 2 = (A.card : ℝ) / (3 ^ n : ℝ)`.
2. Large-spectrum bound: letting `Δ = Finset.univ.filter (fun γ => c * α ^ 2 ≤ ‖fHat A γ‖)`,
   we have `(Δ.card : ℝ) ≤ (c ^ 2 * α ^ 3)⁻¹`.

Credit: @yhay81

Not stated here: the lower bound `|Δ| ≥ n^3` for cap-sets with no strong increments, or the
Bateman-Katz additive structure theorem for `Δ`.
-/

namespace OMA.S_mo_201269

/-- Primitive cube root of unity `ω = exp(2πi/3)`. -/
noncomputable def omega3 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 3)

/-- Additive character `χ_γ(x) = ω^(γ · x)` on `𝔽_3^n`. -/
noncomputable def charF3 {n : ℕ} (γ x : Fin n → ZMod 3) : ℂ :=
  ∏ i : Fin n, omega3 ^ (γ i * x i).val

/-- Normalized Fourier coefficient `Â(γ)` of the indicator of `A ⊆ 𝔽_3^n`. -/
noncomputable def fHat {n : ℕ} (A : Finset (Fin n → ZMod 3)) (γ : Fin n → ZMod 3) : ℂ :=
  ((3 ^ n : ℝ) : ℂ)⁻¹ * ∑ x ∈ A, charF3 γ x

theorem main :
    ∀ (n : ℕ) (A : Finset (Fin n → ZMod 3)) (c : ℝ),
      0 < A.card →
      0 < c →
      let α : ℝ := (A.card : ℝ) / (3 ^ n : ℝ)
      (∑ γ : Fin n → ZMod 3, ‖fHat A γ‖ ^ 2 = α) ∧
      (((Finset.univ.filter (fun γ : Fin n → ZMod 3 => c * α ^ 2 ≤ ‖fHat A γ‖)).card : ℝ) ≤
        (c ^ 2 * α ^ 3)⁻¹) := by
  sorry

end OMA.S_mo_201269
