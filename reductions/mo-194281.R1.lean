import OMAStatements.S_mo_194281

-- Reduction mo-194281.R1 of Is $\Box(\omega+1)^\omega$ ultraparacompact?
-- Credit: @EN1AK
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_194281_R1

open OMA.S_mo_194281

/-- Countable basic-box covers admit a pairwise disjoint basic-box refinement. -/
def H1 : Prop :=
  ∀ C : Set (Set (ℕ → WithTop ℕ)), C.Countable →
    (∀ B ∈ C, IsBasicBox B) → ⋃₀ C = Set.univ →
    ∃ D : Set (Set (ℕ → WithTop ℕ)),
      (∀ B ∈ D, IsBasicBox B) ∧ ⋃₀ D = Set.univ ∧
      (∀ B ∈ D, ∃ B' ∈ C, B ⊆ B') ∧
      ∀ B ∈ D, ∀ B' ∈ D, B ≠ B' → Disjoint B B'

/-- Uncountable basic-box covers admit a pairwise disjoint basic-box refinement. -/
def H2 : Prop :=
  ∀ C : Set (Set (ℕ → WithTop ℕ)), ¬ C.Countable →
    (∀ B ∈ C, IsBasicBox B) → ⋃₀ C = Set.univ →
    ∃ D : Set (Set (ℕ → WithTop ℕ)),
      (∀ B ∈ D, IsBasicBox B) ∧ ⋃₀ D = Set.univ ∧
      (∀ B ∈ D, ∃ B' ∈ C, B ⊆ B') ∧
      ∀ B ∈ D, ∀ B' ∈ D, B ≠ B' → Disjoint B B'

theorem main : H1 → H2 → type_of% @OMA.S_mo_194281.main := by
  intro h₁ h₂ C hC hcover
  by_cases h : C.Countable
  · exact h₁ C h hC hcover
  · exact h₂ C h hC hcover

end OMA.R_mo_194281_R1
