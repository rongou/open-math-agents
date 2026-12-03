import Mathlib

namespace OMA.S_mo_64058

/-- A quota-extension step for the row-selection problem in MathOverflow
64058: any seed rows within each block, using at most its quota, can be
extended to exactly that quota without decreasing their combined span.
This does not find the initial spanning seed or prove an algorithmic
complexity bound.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (K V I : Type*) [Field K] [AddCommGroup V] [Module K V]
    [DecidableEq V] (B S : I → Finset V) (k : I → ℕ),
    (∀ i, S i ⊆ B i ∧ (S i).card ≤ k i ∧ k i ≤ (B i).card) →
    ∃ T : I → Finset V,
      (∀ i, S i ⊆ T i ∧ T i ⊆ B i ∧ (T i).card = k i) ∧
      Submodule.span K (⋃ i, (S i : Set V)) ≤ Submodule.span K (⋃ i, (T i : Set V)) := by
  sorry

end OMA.S_mo_64058