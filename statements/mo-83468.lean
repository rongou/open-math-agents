import Mathlib

namespace OMA.S_mo_83468

/-- In any sound computably enumerable formal theory (such as ZFC), if a family of statements
indexed by `ℕ` has an undecidable truth set `Truth`, then infinitely many statements in the
family must be independent of the theory (neither provable nor refutable). -/
theorem main :
    ∀ (Provable Refutable Truth : Set ℕ),
      REPred (· ∈ Provable) →
      REPred (· ∈ Refutable) →
      Provable ⊆ Truth →
      Refutable ⊆ Truthᶜ →
      ¬ ComputablePred (· ∈ Truth) →
      Set.Infinite (Provable ∪ Refutable)ᶜ := by
  sorry

end OMA.S_mo_83468
