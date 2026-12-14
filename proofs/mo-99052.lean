import OMAStatements.S_mo_99052

theorem OMA.solution : type_of% @OMA.S_mo_99052.main := by
  intro X Y Z
  constructor
  · rintro ⟨x, y, z, h0, rfl, rfl, rfl⟩
    have hz : z = -x - y := by linear_combination h0
    subst hz
    ring
  · intro h
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq X (n := 2) (by norm_num)
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq Y (n := 2) (by norm_num)
    have h2 : (X + Y - Z - 2 * x * y) * (X + Y - Z + 2 * x * y) = 0 := by
      linear_combination h - 4 * y ^ 2 * hx - 4 * X * hy
    rcases mul_eq_zero.mp h2 with h3 | h3
    · refine ⟨x, -y, y - x, by ring, hx, ?_, ?_⟩
      · rw [neg_sq]
        exact hy
      · linear_combination hx + hy + h3
    · refine ⟨x, y, -x - y, by ring, hx, hy, ?_⟩
      linear_combination hx + hy + h3
