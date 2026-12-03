import OMAStatements.S_oeis_a230022

-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a230022_R1

open OMA.S_oeis_a230022

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem smallValues : a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 2 ∧ a 5 = 3 ∧ a 8 = 4 ∧ a 11 = 5 ∧ a 26 = 5 := by
  decide

/-- The quantitative lower bound on the number of different block counts. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n - 1 ≤ a n ^ 2

/-- Equality outside the two known cases can occur only at `r^2+1`. Exclude it there. -/
def H2 : Prop := ∀ r : ℕ, 1 < r → r ≠ 5 → a (r ^ 2 + 1) ≠ r

/-- Realize the remaining values of the sequence. Values 1 through 5 have finite witnesses. -/
def H3 : Prop := ∀ m : ℕ, 5 < m → ∃ n, 0 < n ∧ a n = m

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a230022.main := by
  intro h₁ h₂ h₃
  obtain ⟨ha₁, ha₂, ha₃, ha₅, ha₈, ha₁₁, ha₂₆⟩ := smallValues
  constructor
  · intro n hn
    refine ⟨h₁ n hn, ?_⟩
    constructor
    · intro heq
      have hn' : n = a n ^ 2 + 1 := by omega
      have hapos : 0 < a n := by
        by_contra! h
        have haz : a n = 0 := by omega
        rw [haz] at hn'
        have hone : n = 1 := by simpa using hn'
        rw [hone, ha₁] at haz
        omega
      by_cases h₁' : a n = 1
      · left
        simpa [h₁'] using hn'
      by_cases h₅' : a n = 5
      · right
        norm_num [h₅'] at hn'
        exact hn'
      have hrefl : a (a n ^ 2 + 1) = a n := congrArg a hn'.symm
      exact (h₂ (a n) (by omega) h₅' hrefl).elim
    · rintro (rfl | rfl)
      · norm_num [ha₂]
      · norm_num [ha₂₆]
  · intro m hm
    by_cases hlarge : 5 < m
    · exact h₃ m hlarge
    interval_cases m
    · exact ⟨1, by decide, ha₁⟩
    · exact ⟨3, by decide, ha₃⟩
    · exact ⟨5, by decide, ha₅⟩
    · exact ⟨8, by decide, ha₈⟩
    · exact ⟨11, by decide, ha₁₁⟩

end OMA.R_oeis_a230022_R1
