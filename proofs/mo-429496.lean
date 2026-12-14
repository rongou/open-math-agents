import OMAStatements.S_mo_429496

theorem OMA.solution : type_of% @OMA.S_mo_429496.main := by
  intro x
  constructor
  · intro h
    have hx := h 0
    norm_num at hx
    constructor
    · by_contra! hx0
      rw [abs_of_neg hx0, abs_of_neg (by linarith : x - 1 < 0)] at hx
      linarith
    · by_contra! hx1
      rw [abs_of_nonneg (by linarith : 0 ≤ x), abs_of_pos (by linarith : 0 < x - 1)] at hx
      linarith
  · rintro ⟨hx0, hx1⟩ z
    rw [abs_of_nonneg hx0, abs_of_nonpos (sub_nonpos.mpr hx1)]
    linarith [le_abs_self z, neg_le_abs (z - 1)]
