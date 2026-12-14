import Mathlib

/-!
# Persistence of a coercive nondegenerate local minimizer

Source: https://mathoverflow.net/questions/506700

Work in a real Hilbert chart on which the constraints and
symmetries have already been removed. A uniformly positive
Hessian at the unperturbed minimum is an invertible gradient
derivative, by self-adjointness and coercivity. The implicit
function theorem gives the local branch, and the Hessian remains
positive on a small neighborhood.
-/

namespace OMA.S_mo_506700

open Set Metric

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (E : ℝ → H → ℝ) (x₀ : H),
      ContDiff ℝ 2 (fun y : ℝ × H => E y.1 y.2) →
      IsLocalMin (E 0) x₀ →
      (∃ c : ℝ, 0 < c ∧ ∀ h : H,
        c * ‖h‖ ^ 2 ≤ (fderiv ℝ (fun x => fderiv ℝ (E 0) x) x₀ h) h) →
      ∃ (δ r : ℝ) (x : ℝ → H), 0 < δ ∧ 0 < r ∧
        x 0 = x₀ ∧ ContDiffOn ℝ 1 x (Ioo (-δ) δ) ∧
        ∀ ε ∈ Ioo (-δ) δ, x ε ∈ ball x₀ r ∧
          ∀ y ∈ ball x₀ r, y ≠ x ε → E ε (x ε) < E ε y := by
  sorry

end OMA.S_mo_506700
