import Mathlib

open Filter
open scoped Topology

namespace OMA.S_mo_433664

/-- https://mathoverflow.net/questions/433664
The standard arcsine density 1/(π√(t(1−t))) diverges at the left endpoint.
Thus it is not continuously extendable there. This is the analytic endpoint
calculation; the Brownian argmax law and general diffusions are not formalized.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    Tendsto (fun t : ℝ => 1 / (Real.pi * Real.sqrt (t * (1 - t))))
      (𝓝[>] (0 : ℝ)) atTop := by
  sorry

end OMA.S_mo_433664