import OMAReductions.R_Irrational_irrational_e_to_e_R1

-- Credit: @Oceanswave

/-!
# Reduction R1 of `Irrational.irrational_e_to_e.R1.H2`

Eliminates cardinal transcendence degree (`Algebra.trdeg`, `Cardinal`, and
`IntermediateField.adjoin`) from Schanuel's conjecture for `n = 2` (`H2` of
`Irrational.irrational_e_to_e.R1`) and discharges both algebraically independent regimes:
* `H1`: any `2`-element algebraically independent family `w : Fin 2 → ℂ` inside
  `Set.range z ∪ Set.range (Complex.exp ∘ z)` immediately implies
  `((2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))`;
* `H2`: the doubly algebraically dependent cross-pair core of Schanuel `n = 2`: for every
  `ℚ`-linearly independent pair `z : Fin 2 → ℂ` with both `¬ AlgebraicIndependent ℚ z` and
  `¬ AlgebraicIndependent ℚ (Complex.exp ∘ z)`, there exist `i, j : Fin 2` such that
  `![z i, Complex.exp (z j)]` is algebraically independent over `ℚ`.
-/

namespace OMA.R_Irrational_irrational_e_to_e_R1_H2_R1

open IntermediateField

/-- Any `2`-element `ℚ`-algebraically independent family contained in
`Set.range z ∪ Set.range (Complex.exp ∘ z)` gives transcendence degree at least `2` for the
Schanuel field. -/
def H1 : Prop :=
  ∀ z : Fin 2 → ℂ,
    (∃ w : Fin 2 → ℂ, Set.range w ⊆ Set.range z ∪ Set.range (Complex.exp ∘ z) ∧
      AlgebraicIndependent ℚ w) →
    ((2 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

/-- Doubly algebraically dependent cross-pair core of Schanuel's conjecture for `n = 2`: if `z` is
`ℚ`-linearly independent while both `z` and `Complex.exp ∘ z` are algebraically dependent over `ℚ`,
then some cross-pair `![z i, Complex.exp (z j)]` is algebraically independent over `ℚ`. -/
def H2 : Prop :=
  ∀ z : Fin 2 → ℂ, LinearIndependent ℚ z →
    ¬ AlgebraicIndependent ℚ z →
    ¬ AlgebraicIndependent ℚ (Complex.exp ∘ z) →
    ∃ i j : Fin 2, AlgebraicIndependent ℚ ![z i, Complex.exp (z j)]

theorem main : H1 → H2 → OMA.R_Irrational_irrational_e_to_e_R1.H2 := by
  intro h1 h2 z hz
  by_cases hza : AlgebraicIndependent ℚ z
  · exact h1 z ⟨z, Set.subset_union_left, hza⟩
  · by_cases hea : AlgebraicIndependent ℚ (Complex.exp ∘ z)
    · exact h1 z ⟨Complex.exp ∘ z, Set.subset_union_right, hea⟩
    · obtain ⟨i, j, hij⟩ := h2 z hz hza hea
      refine h1 z ⟨![z i, Complex.exp (z j)], ?_, hij⟩
      rintro _ ⟨k, rfl⟩
      fin_cases k
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨j, rfl⟩

end OMA.R_Irrational_irrational_e_to_e_R1_H2_R1
