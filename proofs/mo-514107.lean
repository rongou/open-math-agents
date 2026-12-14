import OMAStatements.S_mo_514107

open OMA.S_mo_514107

theorem OMA.solution : type_of% @OMA.S_mo_514107.main := by
  intro r q inst _ l _ k m
  classical
  set S := divisorClasses r q
  let T := S.map (Equiv.mulLeft (⟨-1, k⟩ : generated r q)).toEmbedding
  have : T.card = S.card := Finset.card_map _
  have := Finset.card_union_add_card_inter S T
  have := (Finset.card_le_univ (S ∪ T)).trans_eq Nat.card_eq_fintype_card.symm
  obtain ⟨x, a⟩ := Finset.card_pos.mp (show 0 < (S ∩ T).card by omega)
  obtain ⟨b, c⟩ := Finset.mem_inter.mp a
  obtain ⟨y, d, rfl⟩ := Finset.mem_map.mp c
  obtain ⟨a, e, f⟩ := (Finset.mem_filter.mp b).2
  obtain ⟨b, g, i⟩ := (Finset.mem_filter.mp d).2
  obtain ⟨c, j⟩ := (Nat.mem_divisors.mp g).1
  refine Finset.card_pos.mpr ⟨a*c, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, by positivity⟩, ?_⟩⟩
  · simpa [pow_two] using Nat.mul_dvd_mul (Nat.mem_divisors.mp e).1 ⟨b, by simpa [mul_comm] using j⟩
  · rw [Nat.cast_mul, f]
    simp [← i, j]
