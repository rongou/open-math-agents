import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Symmetry-to-kernel and weighted Wronskian non-degeneracy for linearized elliptic ODEs

Source: https://mathoverflow.net/questions/406586
Credit: @yhay81

The question asks for techniques to prove non-degeneracy of the linearized
weighted divergence-form operator `-(a(x) v')' = p a(x) U^{p - 1} v` associated
to a family of solutions `-(a(x) U_λ')' = a(x) U_λ^p`.

We formalize the two core Sturm-Liouville / Wronskian mechanisms:
1. **Symmetry-to-kernel (parameter differentiation):** if a smooth 1-parameter
   family satisfies `L(U_λ) = a * (U_λ)^p` with `∂_λ (L U_λ)|_{lam₀} = L v` and
   `∂_λ U_λ|_{lam₀} = v`, then `v` solves the linearized equation
   `L v = p * a * (U_{lam₀})^{p - 1} * v`.
2. **Weighted Wronskian constancy and non-degeneracy:** for any two solutions
   `v₁, v₂` of `-(a v')' = q v` on `ℝ`, the weighted Wronskian
   `W(x) = v₁(x) (a(x) v₂'(x)) - (a(x) v₁'(x)) v₂(x)` is constant on `ℝ`.
   Consequently, if `W(x) → 0` as `x → +∞` and `a(x) ≠ 0`, `v₁(x) ≠ 0`
   everywhere, then `v₂` is a constant scalar multiple of `v₁` (1D kernel
   non-degeneracy).
-/

open Filter Topology

namespace OMA.S_mo_406586

/-- Weighted Wronskian `W_a(v₁, v₂)(x) = v₁(x) (a(x) v₂'(x)) - (a(x) v₁'(x)) v₂(x)`. -/
noncomputable def weightedWronskian (a v₁ v₂ : ℝ → ℝ) (x : ℝ) : ℝ :=
  v₁ x * (a x * deriv v₂ x) - (a x * deriv v₁ x) * v₂ x

theorem main :
    (∀ (p : ℕ) (a : ℝ) (U LU : ℝ → ℝ) (lam₀ v Lv : ℝ),
      (∀ lam : ℝ, LU lam = a * (U lam) ^ p) →
      HasDerivAt U v lam₀ →
      HasDerivAt LU Lv lam₀ →
      Lv = (p : ℝ) * a * (U lam₀) ^ (p - 1) * v) ∧
    (∀ (a q v₁ v₂ : ℝ → ℝ),
      Differentiable ℝ v₁ →
      Differentiable ℝ v₂ →
      Differentiable ℝ (fun x => a x * deriv v₁ x) →
      Differentiable ℝ (fun x => a x * deriv v₂ x) →
      (∀ x : ℝ, -deriv (fun t => a t * deriv v₁ t) x = q x * v₁ x) →
      (∀ x : ℝ, -deriv (fun t => a t * deriv v₂ t) x = q x * v₂ x) →
      (∀ x y : ℝ, weightedWronskian a v₁ v₂ x = weightedWronskian a v₁ v₂ y) ∧
      (Tendsto (weightedWronskian a v₁ v₂) atTop (𝓝 0) →
        (∀ x : ℝ, a x ≠ 0) →
        (∀ x : ℝ, v₁ x ≠ 0) →
        ∃ c : ℝ, ∀ x : ℝ, v₂ x = c * v₁ x)) := by
  sorry

end OMA.S_mo_406586
