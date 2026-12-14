import OMAReductions.R_oeis_a267861_R1_H2_R1
import Mathlib

-- Credit: @chaselario
-- If both unit-weight slots vanish, take the first nonzero weighted
-- slot and split its coefficient using only the vacant earlier slots:
-- 2 = 1+1, 3 = 1+2, 4 = 1+3, and 6 = 1+2+3.
theorem OMA.solution : OMA.R_oeis_a267861_R1_H2_R1.H2 := by
  rintro n hn ⟨u, v, w, x, y, z, rfl⟩
  dsimp only at hn ⊢
  by_cases hu : u = 0
  · subst u
    by_cases hv : v = 0
    · subst v
      by_cases hw : w = 0
      · subst w
        by_cases hx : x = 0
        · subst x
          by_cases hy : y = 0
          · subst y
            have hz : z ≠ 0 := by
              rintro rfl
              norm_num at hn
            exact ⟨0, z, z, z, 0, 0, Nat.zero_le _, Nat.pos_of_ne_zero hz, by ring⟩
          exact ⟨0, y, 0, y, 0, z, Nat.zero_le _, Nat.pos_of_ne_zero hy, by ring⟩
        exact ⟨0, x, x, 0, y, z, Nat.zero_le _, Nat.pos_of_ne_zero hx, by ring⟩
      exact ⟨w, w, 0, x, y, z, le_rfl, Nat.pos_of_ne_zero hw, by ring⟩
    exact ⟨0, v, w, x, y, z, Nat.zero_le _, Nat.pos_of_ne_zero hv, rfl⟩
  rcases le_total u v with h | h
  · exact ⟨u, v, w, x, y, z, h, (Nat.pos_of_ne_zero hu).trans_le h, rfl⟩
  · exact ⟨v, u, w, x, y, z, h, Nat.pos_of_ne_zero hu, by ring⟩
