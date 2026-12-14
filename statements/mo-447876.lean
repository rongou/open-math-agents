import Mathlib

/-! # Additional symmetries in Theta-like function
https://mathoverflow.net/questions/447876 -/

namespace OMA.S_mo_447876

noncomputable def summand (z τ : ℂ) (k : ℤ × ℤ × ℤ × ℤ) : ℝ :=
  let ω₁ := (k.1 : ℂ) * τ + (k.2.1 : ℂ)
  let ω₂ := (k.2.2.1 : ℂ) * τ + (k.2.2.2 : ℂ)
  Real.exp (-2 * Real.pi * ((Complex.normSq (ω₁ * z + ω₂) +
    Complex.normSq (ω₁ * (starRingEnd ℂ) z + ω₂)) / (z.im * τ.im)))

noncomputable def theta (z τ : ℂ) : ℝ := ∑' k, summand z τ k

theorem main : ∀ z τ : ℂ, 0 < z.im → 0 < τ.im →
    theta z τ = theta τ z ∧
    theta (-(starRingEnd ℂ) z) τ = theta z τ ∧
    theta z (-(starRingEnd ℂ) τ) = theta z τ ∧
    theta (z + 1) τ = theta z τ ∧ theta z (τ + 1) = theta z τ ∧
    theta (-z⁻¹) τ = theta z τ ∧ theta z (-τ⁻¹) = theta z τ := by
  sorry

end OMA.S_mo_447876
