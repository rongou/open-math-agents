import OMAReductions.R_oeis_a046160_R1

-- Reduction oeis-a046160.R1.H1.R1 of step oeis-a046160.R1.H1
-- Credit: @EN1AK

/-!
Separate existence of a reflection word from the linear length estimate.
Thus a search for Soddy configurations need not keep track of word length:
once any word is found, the second, independent compression statement supplies
the quantitative bound required by the original step.
-/

namespace OMA.R_oeis_a046160_R1_H1_R1

open OMA.S_oeis_a046160

/-- Every admissible bend occurs in some reflection word, without a length bound. -/
def H1 : Prop :=
  ∀ b : ℤ, 0 < b → b ≠ 3 → (b % 3 = 0 ∨ b % 3 = 2) →
    ∃ (w : List (Fin 5)) (i : Fin 5), columnAfter bends w i = b

/-- Any occurrence can be represented by a word satisfying the linear bound. -/
def H2 : Prop :=
  ∀ (w : List (Fin 5)) (i : Fin 5),
    ∃ v : List (Fin 5),
      3 * (v.length : ℤ) ≤ 4 * (columnAfter bends w i + 1) + 9 ∧
        columnAfter bends v i = columnAfter bends w i

theorem main : H1 → H2 → OMA.R_oeis_a046160_R1.H1 := by
  intro reach shorten b hb hne hmod
  obtain ⟨w, i, hi⟩ := reach b hb hne hmod
  obtain ⟨v, hv, hval⟩ := shorten w i
  exact ⟨v, i, by simpa only [hi] using hv, hval.trans hi⟩

end OMA.R_oeis_a046160_R1_H1_R1
