import OMAStatements.S_mo_471469
-- Lift x to u = -t⁻¹ • (y + b), so y - f u is a cycle; hf corrects it, and simp [*] checks both equations.
theorem OMA.solution : type_of% @OMA.S_mo_471469.main := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q _ f _ _ _ hc s t _ _ hf hg x y
  refine ⟨fun ⟨hx, hy⟩ => ?_, by rintro ⟨u, v, rfl, rfl⟩; simp [*]⟩
  obtain ⟨u, rfl⟩ : ∃ u, q u = x := let ⟨b, hb⟩ := hg x hx; ⟨-t⁻¹ • (y + b), by simp [*, eq_neg_of_add_eq_zero_left (hb ▸ hy)]⟩
  have hz : q (y - f u) = 0 := by simpa using congr($hy - $(hc u))
  obtain ⟨a, ha⟩ := hf _ hz
  refine ⟨u + s⁻¹ • (y - f u), -s⁻¹ • a, ?_, ?_⟩ <;> simp [*]
  abel
