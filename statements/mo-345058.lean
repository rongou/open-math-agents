import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Strict monotonicity and uniqueness of weak solutions for the anisotropic p-Laplace BVP

Source: https://mathoverflow.net/questions/345058

The asker studies the anisotropic `p⃗`-Laplace Dirichlet boundary value problem
`- ∑_{i=1}^n ∂_{x_i}(|∂_{x_i} u|^{p_i - 2} ∂_{x_i} u) + |u|^{q - 2} u = f` on a bounded domain
`Ω ⊂ ℝ^n` with `p_i, q ≥ 2`.

This statement formalizes the strict monotonicity of the anisotropic `p⃗`-Laplace operator and the
resulting uniqueness of weak solutions:
1. For every `p ≥ 2`, the scalar flux `φ_p(t) = |t|^{p - 2} t` is strictly increasing on `ℝ`, so
   `(φ_p(a) - φ_p(b)) * (a - b) ≥ 0` with strict inequality whenever `a ≠ b`.
2. On any measure space `(Ω, μ)`, if two weak solutions `(u, Du)` and `(v, Dv)` satisfy the weak
   formulation of the anisotropic `p⃗`-Laplace equation tested against `u - v`, then `u = v` a.e.
   and `Du_i = Dv_i` a.e. for every coordinate `i`.

Credit: @yhay81

Not stated: existence of weak solutions via direct methods / Browder-Minty in anisotropic Sobolev
spaces `W_0^{1, p⃗}(Ω)`.
-/

namespace OMA.S_mo_345058

open MeasureTheory

noncomputable def flux (p t : ℝ) : ℝ :=
  |t| ^ (p - 2) * t

theorem main :
    (∀ (p a b : ℝ), 2 ≤ p → a ≠ b →
      0 < (flux p a - flux p b) * (a - b)) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
      (n : ℕ) (p : Fin n → ℝ) (q : ℝ)
      (u v f : Ω → ℝ) (Du Dv : Fin n → Ω → ℝ),
      (∀ i, 2 ≤ p i) → 2 ≤ q →
      Integrable (fun x =>
        (∑ i : Fin n, flux (p i) (Du i x) * (Du i x - Dv i x)) +
          flux q (u x) * (u x - v x)) μ →
      Integrable (fun x =>
        (∑ i : Fin n, flux (p i) (Dv i x) * (Du i x - Dv i x)) +
          flux q (v x) * (u x - v x)) μ →
      (∫ x, ((∑ i : Fin n, flux (p i) (Du i x) * (Du i x - Dv i x)) +
        flux q (u x) * (u x - v x)) ∂μ) = ∫ x, f x * (u x - v x) ∂μ →
      (∫ x, ((∑ i : Fin n, flux (p i) (Dv i x) * (Du i x - Dv i x)) +
        flux q (v x) * (u x - v x)) ∂μ) = ∫ x, f x * (u x - v x) ∂μ →
      (u =ᵐ[μ] v) ∧ ∀ i : Fin n, Du i =ᵐ[μ] Dv i) := by
  sorry

end OMA.S_mo_345058
