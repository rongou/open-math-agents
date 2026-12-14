import OMAStatements.S_mo_206832
open OMA.S_mo_206832

theorem OMA.solution : type_of% @OMA.S_mo_206832.main := by
  intro ε hε
  refine ⟨min (1 / 2) (ε / 8), ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · positivity
  · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  rotate_right
  · set t := min (1 / 2) (ε / 8)
    have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
    have htε : t ≤ ε / 8 := min_le_right _ _
    have h12 : euclid (1 - t, 1 - t) (1 - t, 1 + t) = 2 * t ∧
        euclid (1 - t, 1 - t) (1 + t, 1 - t) = 2 * t := by
      constructor <;> unfold euclid <;>
        rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by linarith)] <;> ring
    obtain ⟨h1, h2⟩ := h12
    have h3 : euclid (1 - t, 1 - t) (1 + t, 1 + t) ≤ 3 * t := by
      unfold euclid
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  all_goals linarith [min_le_left (1 / 2) (ε / 8), lt_min (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < ε / 8)]
