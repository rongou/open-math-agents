import Mathlib

namespace OMA.S_mo_132869

/-- The Neumann cosine-mode singular-value sequence associated with the
usual `H¹(0,1) → L²(0,1)` embedding is square summable but not summable.
This corrects the trace-class suggestion in MathOverflow 132869: the
series calculation below distinguishes Hilbert–Schmidt from trace-class
behavior. Identification of these numbers with the operator's singular
values is not formalized here.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    (¬ Summable (fun n : ℕ => 1 / Real.sqrt (1 + (Real.pi*(n : ℝ))^2))) ∧
    Summable (fun n : ℕ => 1 / (1 + (Real.pi*(n : ℝ))^2)) := by
  sorry

end OMA.S_mo_132869