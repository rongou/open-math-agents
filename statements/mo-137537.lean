import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Drift-independent H¹ energy estimate and uniqueness for elliptic PDE with divergence-free drift

Source: https://mathoverflow.net/questions/137537

The asker considers the elliptic advection-diffusion equation
`u · ∇c = Δc - a₁ c + ρ` on a bounded domain `Ω ⊂ ℝ²` with divergence-free drift
`div u = 0`, `u ∈ L²`, `ρ ∈ L²`, and Dirichlet (or Neumann) boundary conditions, noting
that Gilbarg–Trudinger assumes `u ∈ L^∞`.

This statement formalizes the core drift-independent `H¹` energy mechanism when `div u = 0`:
1. In 1D on `[0, L]` with homogeneous Dirichlet boundary conditions `c(0) = c(L) = 0`,
   an arbitrary constant divergence-free drift `u₀ : ℝ` (with no bound on `|u₀|`), and
   `a₁ > 0`, every `C²` solution to `u₀ c' = c'' - a₁ c + ρ` satisfies:
   - exact drift cancellation `∫_0^L (u₀ c') c = 0`,
   - exact energy identity `∫_0^L (c')² + a₁ ∫_0^L c² = ∫_0^L ρ c`,
   - drift-independent `H¹` a priori bound
     `∫_0^L (c')² + (a₁ / 2) ∫_0^L c² ≤ (1 / (2 a₁)) ∫_0^L ρ²`,
   - uniqueness of solutions (`ρ = 0` on `[0, L]` implies `c = 0` on `[0, L]`).
2. In the abstract variational formulation (covering bounded `Ω ⊂ ℝ²` with `div u = 0` and
   Dirichlet or no-flux boundary conditions), any skew-symmetric drift form `b(v, v) = 0`
   (with no boundedness assumption on `b`) drops out of the energy balance, giving the
   same drift-independent `H¹` bound `n₁(c)² + (a₁ / 2) n₀(c)² ≤ M² / (2 a₁)`.

Credit: @yhay81
-/

namespace OMA.S_mo_137537

theorem main :
    (∀ (L a₁ u₀ : ℝ) (c c' c'' ρ : ℝ → ℝ),
      0 ≤ L → 0 < a₁ →
      (∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt c (c' x) x) →
      (∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt c' (c'' x) x) →
      ContinuousOn c' (Set.Icc (0 : ℝ) L) →
      ContinuousOn c'' (Set.Icc (0 : ℝ) L) →
      ContinuousOn ρ (Set.Icc (0 : ℝ) L) →
      (∀ x ∈ Set.Icc (0 : ℝ) L, u₀ * c' x = c'' x - a₁ * c x + ρ x) →
      c 0 = 0 → c L = 0 →
      (∫ x in (0 : ℝ)..L, (u₀ * c' x) * c x) = 0 ∧
      (∫ x in (0 : ℝ)..L, (c' x) ^ 2) + a₁ * (∫ x in (0 : ℝ)..L, (c x) ^ 2) =
        ∫ x in (0 : ℝ)..L, ρ x * c x ∧
      (∫ x in (0 : ℝ)..L, (c' x) ^ 2) + (a₁ / 2) * (∫ x in (0 : ℝ)..L, (c x) ^ 2) ≤
        (1 / (2 * a₁)) * (∫ x in (0 : ℝ)..L, (ρ x) ^ 2) ∧
      ((∀ x ∈ Set.Icc (0 : ℝ) L, ρ x = 0) → ∀ x ∈ Set.Icc (0 : ℝ) L, c x = 0)) ∧
    (∀ (H : Type) (n₀ n₁ : H → ℝ) (b : H → H → ℝ) (f : H → ℝ) (a₁ M : ℝ) (c : H),
      0 < a₁ →
      (∀ v : H, b v v = 0) →
      |f c| ≤ M * n₀ c →
      n₁ c ^ 2 + b c c + a₁ * n₀ c ^ 2 = f c →
      n₁ c ^ 2 + (a₁ / 2) * n₀ c ^ 2 ≤ M ^ 2 / (2 * a₁)) := by
  sorry

end OMA.S_mo_137537
