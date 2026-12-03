import Mathlib

/-! Source: https://mathoverflow.net/questions/455929 -/

namespace OMA.S_mo_455929

open Filter Topology
open scoped NNReal

/-- With only the approximating drifts assumed Lipschitz, locally uniform
convergence of the drifts does not force convergence of the solutions.
The counterexample is an RDE with zero diffusion, on the time interval
[0,1] and with a common initial value. -/
theorem main :
    ∃ (b : ℝ → ℝ) (bN Y : ℕ → ℝ → ℝ),
      (∀ n, ∃ K : ℝ≥0, LipschitzWith K (bN n)) ∧
      (∀ K : Set ℝ, IsCompact K →
        TendstoUniformlyOn bN b atTop K) ∧
      (∀ n, Y n 0 = 0 ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (Y n) (bN n (Y n t)) (Set.Icc 0 1) t) ∧
      ¬ ∃ y : ℝ, Tendsto (fun n => Y n 1) atTop (𝓝 y) := by sorry

end OMA.S_mo_455929
