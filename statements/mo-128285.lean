import Mathlib
/-! # The first eigenvalue of a branching process matrix
https://mathoverflow.net/questions/128285

The spectral radius is the exponential growth factor of the expected matrix
powers, and hence gives the asymptotic exponential growth rate of expected
population sizes. -/
namespace OMA.S_mo_128285
open Filter Topology
open scoped Matrix.Norms.Operator
 theorem main : ∀ (d : ℕ) [NeZero d] (M : Matrix (Fin d) (Fin d) ℝ),
    (∀ i j, 0 ≤ M i j) →
    Filter.Tendsto
      (fun n : ℕ => ENNReal.rpow (↑‖((M.map Complex.ofRealHom) ^ n)‖₊) (1 / (n : ℝ)))
      Filter.atTop (nhds (spectralRadius ℂ (M.map Complex.ofRealHom))) := by sorry
end OMA.S_mo_128285
