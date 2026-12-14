import Mathlib

namespace OMA.S_oeis_a004062

open Filter
open scoped Topology

private def repunit (k : ℕ) : ℕ := (6 ^ k - 1) / 5

private def primeRepunitCount (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter fun k => (repunit k).Prime ∧ repunit k ≤ x).card

private noncomputable def logSix (x : ℝ) : ℝ := Real.log x / Real.log 6

/-- OEIS A004062 (https://oeis.org/A004062).
The base-six occurrence-rate conjecture in Bourdelais's counting form:
the number of prime repunits at most x is asymptotic to exp(γ) log₆(log₆ x),
where γ is the Euler–Mascheroni constant. -/
theorem main :
    Tendsto (fun x : ℕ => (primeRepunitCount x : ℝ) / logSix (logSix (x : ℝ)))
      atTop (𝓝 (Real.exp Real.eulerMascheroniConstant)) := by
  sorry

end OMA.S_oeis_a004062
