import OMAStatements.S_oeis_a213687

theorem OMA.solution : type_of% @OMA.S_oeis_a213687.main := by
  intro k t
  first
    | dsimp only
      refine ⟨by omega, by positivity, by positivity, by positivity, ?_⟩
      push_cast
      have h1 : (0 : ℚ) < 1 + (k : ℚ) := by positivity
      have h2 : (0 : ℚ) < 2 * (t : ℚ) + 1 := by positivity
      have h3 : (0 : ℚ) < 3 + 4 * (k : ℚ) + 7 * (t : ℚ) + 8 * (k : ℚ) * (t : ℚ) := by positivity
      field_simp
      ring
    | refine ⟨by unfold OMA.S_oeis_a213687.esValue; omega, ?_⟩
      unfold OMA.S_oeis_a213687.esValue
      push_cast
      have h1 : (0 : ℚ) < 1 + (k : ℚ) := by positivity
      have h2 : (0 : ℚ) < 2 * (t : ℚ) + 1 := by positivity
      have h3 : (0 : ℚ) < 3 + 4 * (k : ℚ) + 7 * (t : ℚ) + 8 * (k : ℚ) * (t : ℚ) := by positivity
      field_simp
      ring
