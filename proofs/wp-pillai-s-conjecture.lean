import OMAStatements.S_wp_pillai_s_conjecture

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_pillai_s_conjecture.main) := fun h =>
  ((Set.infinite_range_of_injective (f := fun k : ℕ => ((k : ℤ) + 1, (1 : ℤ))) fun a b => by simp).mono
    (by rintro _ ⟨k, rfl⟩; simp)) (h 0 0 0 3 3 (by norm_num) (by norm_num) (by norm_num))
