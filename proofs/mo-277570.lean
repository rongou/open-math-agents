import OMAStatements.S_mo_277570

/-!
Original solution: @Genbox (PRs 81733, 80052). Shorter version: the radial and angular parts
factor as r(1-r)(r-3) and r(2-r) with r = x^2 + y^2. If both vanish then r = 0, since
r = r(1-r)(r-3) - (r-2) r(2-r).
-/

open OMA.S_mo_277570
theorem OMA.solution : type_of% @OMA.S_mo_277570.main := by
  intro x y
  have hr : x * P x y + y * Q x y = (x^2+y^2) * (1-(x^2+y^2)) * ((x^2+y^2)-3) := by unfold P Q; ring
  have ha : x * Q x y - y * P x y = (x^2+y^2) * (2-(x^2+y^2)) := by unfold P Q; ring
  dsimp
  rw [hr, ha]
  refine ⟨fun h => by simp [h], fun h => by norm_num [h], fun h1 h3 => by
    nlinarith [mul_pos (mul_pos (by linarith : 0 < x^2+y^2) (sub_pos.2 h1)) (sub_pos.2 h3)],
    ⟨fun ⟨hp, hq⟩ => ?_, by rintro ⟨rfl, rfl⟩; norm_num [P, Q]⟩⟩
  rw [hp, hq] at hr ha
  exact mul_self_add_mul_self_eq_zero.1 (by linear_combination -hr + (x^2+y^2-2) * ha)
