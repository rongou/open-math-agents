import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Exact isoperimetric identity P² = 4πA - KA² on constant-curvature surfaces

Source: https://mathoverflow.net/questions/303403
Credit: @yhay81

The question asks for the small-area perimeter expansion `P² = 4 π A - A² K + …`
and monotonicity in Gaussian curvature `K` for small perimeter-minimizing
disks on surfaces (comments note reducing to the constant-curvature model
spaces `S²(1/√K)`, `ℝ²`, `H²(1/√(-K))`, where geodesic disks are exact
isoperimetric minimizers).

We formalize the exact constant-curvature geodesic disk formulas and prove:
1. **Spherical case (`K > 0`, `R = 1 / √K`):** for `P = 2 π R sin(r / R)` and
   `A = 2 π R² (1 - cos(r / R))`, the exact isoperimetric identity
   `P² = 4 π A - K A²` holds identically;
2. **Hyperbolic case (`K < 0`, `R = 1 / √(-K)`):** for `P = 2 π R sinh(r / R)`
   and `A = 2 π R² (cosh(r / R) - 1)`, the exact isoperimetric identity
   `P² = 4 π A - K A²` holds identically;
3. **Euclidean case (`K = 0`):** for `P = 2 π r` and `A = π r²`, `P² = 4 π A`;
4. **Strict monotonicity in Gaussian curvature `K`:** for fixed `A > 0`,
   if `P₁, P₂ ≥ 0` satisfy `P_i² = 4 π A - K_i A²` and `K₁ < K₂`, then
   `P₂ < P₁` (in particular `P(K > 0) < P(K = 0) < P(K < 0)`).
-/

namespace OMA.S_mo_303403

theorem main :
    (∀ (K r : ℝ), 0 < K →
      let R := 1 / Real.sqrt K
      let P := 2 * Real.pi * R * Real.sin (r / R)
      let A := 2 * Real.pi * R ^ 2 * (1 - Real.cos (r / R))
      P ^ 2 = 4 * Real.pi * A - K * A ^ 2) ∧
    (∀ (K r : ℝ), K < 0 →
      let R := 1 / Real.sqrt (-K)
      let P := 2 * Real.pi * R * Real.sinh (r / R)
      let A := 2 * Real.pi * R ^ 2 * (Real.cosh (r / R) - 1)
      P ^ 2 = 4 * Real.pi * A - K * A ^ 2) ∧
    (∀ (r : ℝ), (2 * Real.pi * r) ^ 2 = 4 * Real.pi * (Real.pi * r ^ 2)) ∧
    (∀ (A K₁ K₂ P₁ P₂ : ℝ), 0 < A → K₁ < K₂ → 0 ≤ P₁ → 0 ≤ P₂ →
      P₁ ^ 2 = 4 * Real.pi * A - K₁ * A ^ 2 →
      P₂ ^ 2 = 4 * Real.pi * A - K₂ * A ^ 2 →
      P₂ < P₁) := by
  sorry

end OMA.S_mo_303403
