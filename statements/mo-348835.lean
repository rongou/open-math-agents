import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Existence and regularity of weak solutions of a semilinear parabolic PDE (mo-348835)

Consider the semilinear parabolic initial-boundary value problem
`u_t - ∑ a^{ij}(x) u_{x_i x_j} = F(u)` on `Ω × (0, T]`, `u|_{t=0} = φ ∈ H¹₀(Ω)`,
where `[a^{ij}]` is uniformly elliptic symmetric positive definite and `F : ℝ → ℝ` is
differentiable with bounded derivative `|F'| ≤ L`.

We formalize the four core Faedo–Galerkin / Evans Ch. 7 pillars establishing
`u ∈ L∞(0, T; H¹₀(Ω)) ∩ L²(0, T; H²(Ω))` with `u_t ∈ L²(Ω × (0, T))` and uniqueness,
in an orthonormal elliptic eigenbasis with eigenvalues `λ_k > 0`:

1. **Global Lipschitz & Quadratic Growth from Bounded `F'`**: If `|F'(s)| ≤ L` for all `s`,
   then `|F(x) - F(y)| ≤ L |x - y|` and `F(x)² ≤ 2 F(0)² + 2 L² x²`.
2. **First Galerkin Energy Estimate (`L∞(0, T; L²) ∩ L²(0, T; H¹₀)`)**: For any `C¹` Galerkin
   solution `u_k'(t) + λ_k u_k(t) = F_k(t)` (`λ_k > 0`) with `‖F(t)‖₂² ≤ C₀ + C₁ ‖u(t)‖₂²`,
   testing against `u` yields `d/dt ‖u‖₂² + 2 ‖u‖_{H¹}² ≤ C₀ + (1 + C₁) ‖u‖₂²` and the
   global-in-time `L²` Grönwall bound.
3. **Second Galerkin Energy Estimate (`L∞(0, T; H¹₀) ∩ L²(0, T; H²)` and `u_t ∈ L²`)**:
   Testing `u_k'(t) + λ_k u_k(t) = F_k(t)` against `u_k'(t)` yields
   `∫₀^t ‖u'(τ)‖₂² dτ + ‖u(t)‖_{H¹}² ≤ ‖u(0)‖_{H¹}² + ∫₀^t ‖F(τ)‖₂² dτ`,
   and the elliptic identity `λ_k u_k = F_k - u_k'` yields the `L²(0, T; H²)` bound
   `∫₀^t ‖u(τ)‖_{H²}² dτ ≤ 2 ∫₀^t ‖F(τ)‖₂² dτ + 2 ∫₀^t ‖u'(τ)‖₂² dτ`.
4. **Continuous Dependence & Uniqueness**: For any two solutions `u, v` with `L`-Lipschitz
   forcing `‖F_u(t) - F_v(t)‖₂² ≤ L² ‖u(t) - v(t)‖₂²`,
   `‖u(t) - v(t)‖₂² ≤ exp(2 L t) ‖u(0) - v(0)‖₂²` for all `t ≥ 0`; in particular,
   `u(0) = v(0)` implies `u(t) = v(t)` for all `t ≥ 0`.
-/

namespace OMA.S_mo_348835

/-- Squared `L²` norm in Galerkin eigenmode coordinates `‖u‖₂² = ∑_k u_k²`. -/
def l2NormSq {M : ℕ} (u : Fin M → ℝ) : ℝ :=
  ∑ k : Fin M, (u k) ^ 2

/-- Squared `H¹₀` (Dirichlet energy) norm `‖u‖_{H¹}² = ∑_k λ_k u_k²`. -/
def h1NormSq {M : ℕ} (lam u : Fin M → ℝ) : ℝ :=
  ∑ k : Fin M, lam k * (u k) ^ 2

/-- Squared `H²` (elliptic operator) norm `‖u‖_{H²}² = ∑_k (λ_k u_k)²`. -/
def h2NormSq {M : ℕ} (lam u : Fin M → ℝ) : ℝ :=
  ∑ k : Fin M, (lam k * u k) ^ 2

/-- Main theorem (mo-348835): Galerkin a priori `L∞(H¹₀) ∩ L²(H²)`, `u_t ∈ L²`, and uniqueness
estimates for the semilinear parabolic PDE `u_t - ∑ a^{ij} u_{x_i x_j} = F(u)`. -/
theorem main :
    -- Part 1: Bounded derivative |F'| ≤ L implies global L-Lipschitz and quadratic growth
    (∀ (F F' : ℝ → ℝ) (L : ℝ),
      0 ≤ L →
      (∀ s : ℝ, HasDerivAt F (F' s) s) →
      (∀ s : ℝ, |F' s| ≤ L) →
      (∀ x y : ℝ, |F x - F y| ≤ L * |x - y|) ∧
      (∀ x : ℝ, (F x) ^ 2 ≤ 2 * (F 0) ^ 2 + 2 * L ^ 2 * x ^ 2)) ∧
    -- Part 2: First Galerkin energy estimate: L∞(0, T; L²) and L²(0, T; H¹₀) control
    (∀ (M : ℕ) (lam : Fin M → ℝ) (u u' F : Fin M → ℝ → ℝ) (C₀ C₁ : ℝ),
      (∀ k : Fin M, 0 < lam k) →
      0 ≤ C₀ → 0 ≤ C₁ →
      (∀ (k : Fin M) (t : ℝ), HasDerivAt (u k) (u' k t) t) →
      (∀ (k : Fin M) (t : ℝ), u' k t + lam k * u k t = F k t) →
      (∀ t : ℝ, 0 ≤ t → l2NormSq (fun k => F k t) ≤ C₀ + C₁ * l2NormSq (fun k => u k t)) →
      (∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun τ => l2NormSq (fun k => u k τ))
          (∑ k : Fin M, 2 * u k t * u' k t) t ∧
        (∑ k : Fin M, 2 * u k t * u' k t) + 2 * h1NormSq lam (fun k => u k t) ≤
          C₀ + (1 + C₁) * l2NormSq (fun k => u k t)) ∧
      (∀ t : ℝ, 0 ≤ t →
        l2NormSq (fun k => u k t) ≤
          Real.exp ((1 + C₁) * t) * l2NormSq (fun k => u k 0) +
            (C₀ / (1 + C₁)) * (Real.exp ((1 + C₁) * t) - 1))) ∧
    -- Part 3: Second Galerkin energy estimate: u ∈ L∞(0, T; H¹₀) ∩ L²(0, T; H²) and u_t ∈ L²
    (∀ (M : ℕ) (lam : Fin M → ℝ) (u u' F : Fin M → ℝ → ℝ),
      (∀ k : Fin M, 0 < lam k) →
      (∀ (k : Fin M) (t : ℝ), HasDerivAt (u k) (u' k t) t) →
      (∀ k : Fin M, Continuous (u' k)) →
      (∀ k : Fin M, Continuous (F k)) →
      (∀ (k : Fin M) (t : ℝ), u' k t + lam k * u k t = F k t) →
      ∀ t : ℝ, 0 ≤ t →
        (∫ τ in (0 : ℝ)..t, l2NormSq (fun k => u' k τ)) + h1NormSq lam (fun k => u k t) ≤
          h1NormSq lam (fun k => u k 0) + ∫ τ in (0 : ℝ)..t, l2NormSq (fun k => F k τ) ∧
        (∫ τ in (0 : ℝ)..t, h2NormSq lam (fun k => u k τ)) ≤
          2 * (∫ τ in (0 : ℝ)..t, l2NormSq (fun k => F k τ)) +
          2 * (∫ τ in (0 : ℝ)..t, l2NormSq (fun k => u' k τ))) ∧
    -- Part 4: L² continuous dependence and uniqueness under L-Lipschitz nonlinearity
    (∀ (M : ℕ) (lam : Fin M → ℝ) (u u' Fu v v' Fv : Fin M → ℝ → ℝ) (L : ℝ),
      (∀ k : Fin M, 0 < lam k) →
      0 ≤ L →
      (∀ (k : Fin M) (t : ℝ), HasDerivAt (u k) (u' k t) t) →
      (∀ (k : Fin M) (t : ℝ), HasDerivAt (v k) (v' k t) t) →
      (∀ (k : Fin M) (t : ℝ), u' k t + lam k * u k t = Fu k t) →
      (∀ (k : Fin M) (t : ℝ), v' k t + lam k * v k t = Fv k t) →
      (∀ t : ℝ, 0 ≤ t →
        l2NormSq (fun k => Fu k t - Fv k t) ≤ L ^ 2 * l2NormSq (fun k => u k t - v k t)) →
      (∀ t : ℝ, 0 ≤ t →
        l2NormSq (fun k => u k t - v k t) ≤
          Real.exp (2 * L * t) * l2NormSq (fun k => u k 0 - v k 0)) ∧
      ((∀ k : Fin M, u k 0 = v k 0) →
        ∀ (k : Fin M) (t : ℝ), 0 ≤ t → u k t = v k t)) := by
  sorry

end OMA.S_mo_348835
