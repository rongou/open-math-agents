import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Asymptotic expansion of the Hessian of the distance function (mo-421716)

Formalization of the asymptotic Taylor expansion of the Hessian / shape operator
`S(r) = Hess r` of the Riemannian distance function `r` along a unit-speed
geodesic, governed by the matrix Riccati equation `S'(r) + S(r)^2 + R(r) = 0`:
1. Exact characterization of the coefficients `A₀, A₁, A₂, A₃, A₄` in the
   noncommutative matrix algebra `Matrix (Fin m) (Fin m) ℝ`:
   `A₀ = 0`, `A₁ = -(1/3) R₀`, `A₂ = -(1/4) R₁`,
   `A₃ = -(1/10) R₂ - (1/45) R₀²`,
   `A₄ = -(1/36) R₃ - (1/72) (R₀ R₁ + R₁ R₀)`.
2. Exact analytic Riccati residual `O(r³)` for the truncated matrix expansion
   `S₃(r) = r⁻¹ I - (1/3) r R₀ - (1/4) r² R₁ - r³ ((1/10) R₂ + (1/45) R₀²)`.
3. General-order unique existence of all Taylor coefficients `A : ℕ → Matrix (Fin m) (Fin m) ℝ`
   solving the Riccati recursion for arbitrary curvature Taylor coefficients.
4. Exact verification on constant-curvature space forms: spherical
   `s₊(r) = λ cos(λ r) / sin(λ r)` (`κ = λ² > 0`) and hyperbolic
   `s₋(r) = λ (e^(λ r) + e^(-λ r)) / (e^(λ r) - e^(-λ r))` (`κ = -λ² < 0`)
   satisfy their exact Riccati ODEs and share the exact `r³` coefficient `-λ⁴ / 45`.
-/

namespace OMA.S_mo_421716

theorem main :
    (∀ (m : ℕ) (R₀ R₁ R₂ R₃ A₀ A₁ A₂ A₃ A₄ : Matrix (Fin m) (Fin m) ℝ),
      ((2 : ℝ) • A₀ = 0 ∧
       (3 : ℝ) • A₁ + A₀ * A₀ + R₀ = 0 ∧
       (4 : ℝ) • A₂ + (A₀ * A₁ + A₁ * A₀) + R₁ = 0 ∧
       (5 : ℝ) • A₃ + (A₀ * A₂ + A₁ * A₁ + A₂ * A₀) + (1 / 2 : ℝ) • R₂ = 0 ∧
       (6 : ℝ) • A₄ + (A₀ * A₃ + A₁ * A₂ + A₂ * A₁ + A₃ * A₀) + (1 / 6 : ℝ) • R₃ = 0) ↔
      (A₀ = 0 ∧
       A₁ = -(1 / 3 : ℝ) • R₀ ∧
       A₂ = -(1 / 4 : ℝ) • R₁ ∧
       A₃ = -(1 / 10 : ℝ) • R₂ - (1 / 45 : ℝ) • (R₀ * R₀) ∧
       A₄ = -(1 / 36 : ℝ) • R₃ - (1 / 72 : ℝ) • (R₀ * R₁ + R₁ * R₀))) ∧
    (∀ (m : ℕ) (R₀ R₁ R₂ : Matrix (Fin m) (Fin m) ℝ),
      let S₃ : ℝ → Matrix (Fin m) (Fin m) ℝ := fun r =>
        r⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) - (1 / 3 : ℝ) • (r • R₀) -
          (1 / 4 : ℝ) • (r ^ 2 • R₁) -
          r ^ 3 • ((1 / 10 : ℝ) • R₂ + (1 / 45 : ℝ) • (R₀ * R₀))
      let S₃' : ℝ → Matrix (Fin m) (Fin m) ℝ := fun r =>
        -(r ^ 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) - (1 / 3 : ℝ) • R₀ -
          (1 / 2 : ℝ) • (r • R₁) -
          (3 * r ^ 2) • ((1 / 10 : ℝ) • R₂ + (1 / 45 : ℝ) • (R₀ * R₀))
      let Rtrunc : ℝ → Matrix (Fin m) (Fin m) ℝ := fun r =>
        R₀ + r • R₁ + (1 / 2 : ℝ) • (r ^ 2 • R₂)
      ∀ (r : ℝ), r ≠ 0 →
        (∀ i j : Fin m, HasDerivAt (fun t : ℝ => S₃ t i j) (S₃' r i j) r) ∧
        S₃' r + S₃ r * S₃ r + Rtrunc r =
          r ^ 3 •
            ((1 / 12 : ℝ) • (R₀ * R₁ + R₁ * R₀) +
             r • ((1 / 16 : ℝ) • (R₁ * R₁) +
               (1 / 3 : ℝ) • (R₀ * ((1 / 10 : ℝ) • R₂ + (1 / 45 : ℝ) • (R₀ * R₀)) +
                 ((1 / 10 : ℝ) • R₂ + (1 / 45 : ℝ) • (R₀ * R₀)) * R₀)) +
             r ^ 2 • ((1 / 4 : ℝ) • (R₁ * ((1 / 10 : ℝ) • R₂ + (1 / 45 : ℝ) • (R₀ * R₀)) +
               ((1 / 10 : ℝ) • R₂ + (1 / 45 : ℝ) • (R₀ * R₀)) * R₁)) +
             r ^ 3 • (((1 / 10 : ℝ) • R₂ + (1 / 45 : ℝ) • (R₀ * R₀)) *
               ((1 / 10 : ℝ) • R₂ + (1 / 45 : ℝ) • (R₀ * R₀))))) ∧
    (∀ (m : ℕ) (c : ℕ → Matrix (Fin m) (Fin m) ℝ),
      ∃! A : ℕ → Matrix (Fin m) (Fin m) ℝ,
        A 0 = 0 ∧
        ∀ k : ℕ, ((k + 3 : ℕ) : ℝ) • A (k + 1) +
          (∑ j ∈ Finset.range (k + 1), A j * A (k - j)) + c k = 0) ∧
    (∀ lam : ℝ, 0 < lam →
      let sPos : ℝ → ℝ := fun r => lam * Real.cos (lam * r) / Real.sin (lam * r)
      let sNeg : ℝ → ℝ := fun r =>
        lam * (Real.exp (lam * r) + Real.exp (-(lam * r))) /
          (Real.exp (lam * r) - Real.exp (-(lam * r)))
      (∀ r : ℝ, Real.sin (lam * r) ≠ 0 → HasDerivAt sPos (-(sPos r ^ 2) - lam ^ 2) r) ∧
      Filter.Tendsto
        (fun r : ℝ => (sPos r - (r⁻¹ - lam ^ 2 / 3 * r)) / r ^ 3)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (-(lam ^ 4 / 45))) ∧
      (∀ r : ℝ, r ≠ 0 → HasDerivAt sNeg (-(sNeg r ^ 2) + lam ^ 2) r) ∧
      Filter.Tendsto
        (fun r : ℝ => (sNeg r - (r⁻¹ + lam ^ 2 / 3 * r)) / r ^ 3)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (-(lam ^ 4 / 45)))) := by
  sorry

end OMA.S_mo_421716
