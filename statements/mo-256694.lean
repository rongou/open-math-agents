import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Caccioppoli gradient absorption step for Δu = f(u) on B_{2r}(0) ⊂ ℝ²

Source: https://mathoverflow.net/questions/256694
Credit: @yhay81

For a solution `u` (`0 ≤ u ≤ 1`) of `Δu = f(u)` on `B_R(0) ⊂ ℝ²`, testing the PDE
with `φ² u` (where `φ = 1` on `B_r(0)` and `φ = 0` outside `B_{2r}(0)`) gives
`∫_{B_{2r}} φ² |∇u|² + 2 ∫_{B_{2r}} φ u (∇u · ∇φ) = -∫_{B_{2r}} f(u) u φ²`.

The question asks: "What is the next step?"
The next step is to apply Young's inequality
`|2 φ u (∇u · ∇φ)| ≤ (1/2) φ² |∇u|² + 2 u² |∇φ|²`,
absorb `(1/2) ∫_{B_{2r}} φ² |∇u|²` into the left-hand side, and restrict to `B_r(0)`
(where `φ = 1`) to obtain the Caccioppoli inequality
`∫_{B_r(0)} |∇u|² ≤ 4 ∫_{B_{2r}(0)} u² |∇φ|² + 2 ∫_{B_{2r}(0)} |f(u)| u φ²`.
-/

namespace OMA.S_mo_256694

open MeasureTheory

/-- Next step (Caccioppoli absorption) after testing `Δu = f(u)` with `φ² u` on `B_{2r}(0) ⊂ ℝ²`:
absorbing the cross term via Young's inequality yields
`∫_{B_r(0)} |∇u|² ≤ 4 ∫_{B_{2r}(0)} u² |∇φ|² + 2 ∫_{B_{2r}(0)} |f(u)| u φ²`. -/
theorem main :
    ∀ (r : ℝ) (u φ : (Fin 2 → ℝ) → ℝ) (f : ℝ → ℝ)
      (grad_u grad_φ : (Fin 2 → ℝ) → Fin 2 → ℝ),
      0 < r →
      let B_r : Set (Fin 2 → ℝ) := {x | (x 0) ^ 2 + (x 1) ^ 2 < r ^ 2}
      let B_2r : Set (Fin 2 → ℝ) := {x | (x 0) ^ 2 + (x 1) ^ 2 < (2 * r) ^ 2}
      let sqNorm : (Fin 2 → ℝ) → ℝ := fun v => (v 0) ^ 2 + (v 1) ^ 2
      let dot2 : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun v w => v 0 * w 0 + v 1 * w 1
      (∀ x ∈ B_2r, 0 ≤ u x) →
      (∀ x ∈ B_r, φ x = 1) →
      IntegrableOn (fun x => φ x ^ 2 * sqNorm (grad_u x)) B_2r →
      IntegrableOn (fun x => 2 * φ x * u x * dot2 (grad_u x) (grad_φ x)) B_2r →
      IntegrableOn (fun x => u x ^ 2 * sqNorm (grad_φ x)) B_2r →
      IntegrableOn (fun x => |f (u x)| * u x * φ x ^ 2) B_2r →
      IntegrableOn (fun x => -(f (u x) * u x * φ x ^ 2)) B_2r →
      (∫ x in B_2r, φ x ^ 2 * sqNorm (grad_u x)) +
          (∫ x in B_2r, 2 * φ x * u x * dot2 (grad_u x) (grad_φ x)) =
        ∫ x in B_2r, -(f (u x) * u x * φ x ^ 2) →
      ∫ x in B_r, sqNorm (grad_u x) ≤
        4 * (∫ x in B_2r, u x ^ 2 * sqNorm (grad_φ x)) +
        2 * (∫ x in B_2r, |f (u x)| * u x * φ x ^ 2) := by
  sorry

end OMA.S_mo_256694
