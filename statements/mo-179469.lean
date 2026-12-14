import Mathlib
/-! # Focal points for the exponential map and Jacobi fields
https://mathoverflow.net/questions/179469

Coordinates for the metric dy² + w(y)² dx². Geo is the unit-speed geodesic
system on the plane, also used on the universal cover of a cylinder. At a
horizontal geodesic the parallel normal is ∂y and K = -w''/w.
-/
namespace OMA.S_mo_179469
noncomputable def f (y : ℝ) := 1-y^2/2+y^4
def Geo (w x y : ℝ → ℝ) : Prop := Differentiable ℝ x ∧ Differentiable ℝ y ∧
  (∃ c : ℝ, ∀ t, w (y t)^2 * deriv x t = c) ∧
  (∀ t, HasDerivAt (deriv y) (w (y t) * deriv w (y t) * (deriv x t)^2) t) ∧
  ∀ t, (deriv y t)^2 + w (y t)^2 * (deriv x t)^2 = 1
open scoped ContDiff
/-- Scalar normal Jacobi equation along a unit horizontal geodesic at height zero. -/
def Jac (w J : ℝ → ℝ) := Differentiable ℝ J ∧
    ∀ t, HasDerivAt (deriv J) (deriv (deriv w) 0 / w 0 * J t) t

theorem main : ((ContDiff ℝ ∞ f ∧ ∀ y, 0 < f y) ∧
  Geo f id (fun _ => 0) ∧
  (∃ J : ℝ → ℝ, Jac f J ∧ J 0 = 0 ∧ J Real.pi = 0 ∧ J (Real.pi/2) ≠ 0) ∧
  ¬ ∃ (x y : ℝ → ℝ) (T : ℝ), 0 < T ∧ Geo f x y ∧ Function.Periodic x T ∧ Function.Periodic y T) ∧
  (∀ w : ℝ → ℝ, ContDiff ℝ ∞ w → (∀ y, 0 < w y) → w 0 = 1 → deriv w 0 = 0 →
   deriv (deriv w) 0 = -1 → ∃ (x y J : ℝ → ℝ), Geo w x y ∧ (∀ t, y t = 0) ∧
   Function.Periodic (fun t => (x t : AddCircle (2*Real.pi))) (2*Real.pi) ∧
   Jac w J ∧ Function.Periodic J (2*Real.pi) ∧ J 0 = 0 ∧ J (Real.pi/2) ≠ 0) := by sorry
end OMA.S_mo_179469
