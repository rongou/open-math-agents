import Mathlib
/-! # Hardy space, Lebesgue space for p < 1
https://mathoverflow.net/questions/215685

Counterexample in dimension one at p = 1/2. Convolution with the Dirac distribution at zero is the identity on test functions. The last clause rules out even uniform L^p bounds on the dilates of any normalized kernel, necessary for its radial maximal function to be in L^p.
-/
namespace OMA.S_mo_215685
open MeasureTheory Filter
open scoped Topology ContDiff
noncomputable def dil (f : ℝ → ℝ) (t x : ℝ) := t⁻¹ * f (t⁻¹ * x)
noncomputable def mass (f : ℝ → ℝ) := ∫ x, Real.sqrt |f x|
theorem main : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    MemLp f (1/2) volume ∧ ((∫ x, f x) = 1 →
    (Tendsto (fun t => mass (dil f t)) (𝓝[>] 0) (𝓝 0) ∧
     ¬ BddAbove (Set.range (fun t : {t : ℝ // 0 < t} => mass (dil f t))))) := by sorry
end OMA.S_mo_215685
