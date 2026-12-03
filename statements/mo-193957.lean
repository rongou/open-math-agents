import Mathlib

open Equiv

namespace OMA.S_mo_193957

/-- One involution cannot generate S₃, so k = 1 cannot satisfy the question's
    requirement that the involutions generate Sₙ for every n. No assertion is
    made for larger k or about the uniform order bounds.
    Source: https://mathoverflow.net/questions/193957
    Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ g : Equiv.Perm (Fin 3), g * g = 1 →
    Subgroup.closure ({g} : Set (Equiv.Perm (Fin 3))) ≠ ⊤ := by
  sorry

end OMA.S_mo_193957