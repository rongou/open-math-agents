import OMAReductions.R_oeis_a275418_R1

-- Reduction oeis-a275418.R1.H3.R1 of step oeis-a275418.R1.H3
-- Credit: @bobcy2015

namespace OMA.R_oeis_a275418_R1_H3_R1

open OMA.S_oeis_a275418

/-- The odd common divisor count is finite; the proof identifies the only prime as 577. -/
def H1 : Prop :=
  {p : ℕ | p.Prime ∧ c (p - 1) = c (p + 1) ∧ (c (p - 1)).Prime ∧ c (p - 1) ≠ 2}.Finite

/-- The remaining common-count-two case is the open prime-triplet-style core. -/
def H2 : Prop :=
  {p : ℕ | p.Prime ∧ c (p - 1) = c (p + 1) ∧ c (p - 1) = 2}.Finite

theorem main : H1 → H2 → OMA.R_oeis_a275418_R1.H3 := by
  intro hodd htwo
  apply Set.Finite.subset (hodd.union htwo)
  intro p hp
  rcases hp with ⟨hp, hleft, hright⟩
  by_cases htwo : c (p - 1) = 2
  · exact Or.inr ⟨hp, hleft, htwo⟩
  · exact Or.inl ⟨hp, hleft, hright, htwo⟩

end OMA.R_oeis_a275418_R1_H3_R1
