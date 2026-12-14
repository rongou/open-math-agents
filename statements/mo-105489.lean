import Mathlib

/-! # Definitions of primary fields
Source: https://mathoverflow.net/questions/105489

The passive law for a local coordinate change equals the active law for its inverse. The argument condition permits principal powers; it holds for Jacobians near 1, as in infinitesimal coordinate changes. Comparing the two laws requires reversing the coordinate change, rather than using the same map in both conventions.
-/
namespace OMA.S_mo_105489

theorem main : ∀ (w : OpenPartialHomeomorph ℂ ℂ) (h : ℝ) (f g : ℂ → ℂ),
    (∀ z ∈ w.source, DifferentiableAt ℂ w z) →
    (∀ u ∈ w.target, DifferentiableAt ℂ w.symm u) →
    (∀ z ∈ w.source, (deriv w z).arg ≠ Real.pi) →
    ((∀ z ∈ w.source, g (w z) = (deriv w z) ^ (-(h : ℂ)) * f z) ↔
    (∀ u ∈ w.target, g u = (deriv w.symm u) ^ (h : ℂ) * f (w.symm u))) := by sorry

end OMA.S_mo_105489
