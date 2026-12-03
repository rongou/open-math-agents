import Mathlib

/-!
# An infinite group with the Jordan–Dedekind chain condition

Source: https://mathoverflow.net/questions/177482
Credit: @marcusbuffett
-/

namespace OMA.S_mo_177482

/-- The Prüfer 2-group gives a stronger property: its subgroup lattice is
linearly ordered, so each interval has just one maximal chain. -/
theorem main :
    ∃ G : Subgroup ℂˣ, Infinite G ∧ ∀ H K : Subgroup G, H ≤ K ∨ K ≤ H := by
  sorry

end OMA.S_mo_177482
