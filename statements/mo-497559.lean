import Mathlib

/-!
# Convergence question on quadratic variation

Source: https://mathoverflow.net/questions/497559
Credit: @marcusbuffett
-/

namespace OMA.S_mo_497559

open scoped BigOperators

open Filter

/-- The Fejér kernel with its removable singularities filled in. -/
noncomputable def fejer (k : ℕ) (t : ℝ) : ℝ :=
  if Real.sin (t / 2) = 0 then k
  else (1 / (k : ℝ)) * (Real.sin ((k : ℝ) * t / 2) / Real.sin (t / 2)) ^ 2

/-- The pointwise limit used as a real function in the proposed quadratic
variation estimator does not exist. The kernels tend to zero off the
singular set and diverge on it. -/
theorem main :
    (∀ t, Real.sin (t / 2) ≠ 0 →
      Tendsto (fun k => fejer k t) atTop (nhds 0)) ∧
    (∀ t, Real.sin (t / 2) = 0 →
      Tendsto (fun k => fejer k t) atTop atTop) ∧
    ¬ (∃ F : ℝ → ℝ, ∀ t, Tendsto (fun k => fejer k t) atTop (nhds (F t))) := by sorry

end OMA.S_mo_497559
