import OMAReductions.R_oeis_a401268_R1

-- Credit: @eltociear
-- If x = (7p+4)/3 is itself a lesser twin prime, it belongs to {q | LesserTwin q ∧ x ≤ q}
-- (x ≤ x) and is a lower bound of that set by its second condition, so it is the least element.

theorem OMA.solution : OMA.R_oeis_a401268_R1.H2 :=
  fun _ _ _ h => ⟨⟨h, le_refl _⟩, fun _ hq => hq.2⟩
