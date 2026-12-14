import OMAReductions.R_DiophantineTuple_rational_7_tuple_R1

-- Credit: @longvvy

/-! Assemble the distinguished rational and six indexed rationals into a seven-element set. -/

theorem OMA.solution : OMA.R_DiophantineTuple_rational_7_tuple_R1.H1 := by
  intro a x ha hx hxa hdistinct hax hxx
  classical
  let e : Fin 6 ↪ ℚ :=
    ⟨x, fun i j h => by
      by_contra hne
      exact hdistinct i j hne h⟩
  let s := Finset.univ.map e
  have hs {y : ℚ} : y ∈ s ↔ ∃ i, x i = y := by
    simp only [s, Finset.mem_map, Finset.mem_univ, true_and] <;> rfl
  have ha_s : a ∉ s := by
    intro h
    obtain ⟨i, hi⟩ := hs.mp h
    exact hxa i hi
  refine ⟨insert a s, ⟨?_, ?_⟩, ?_⟩
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ha
    · obtain ⟨i, rfl⟩ := hs.mp hy
      exact hx i
  · intro y hy z hz hyz
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact (hyz rfl).elim
      · obtain ⟨i, rfl⟩ := hs.mp hz
        exact hax i
    · obtain ⟨i, rfl⟩ := hs.mp hy
      rcases Finset.mem_insert.mp hz with rfl | hz
      · simpa [mul_comm] using hax i
      · obtain ⟨j, rfl⟩ := hs.mp hz
        rcases lt_or_gt_of_ne (fun h : i = j => hyz (congrArg x h)) with hij | hji
        · exact hxx i j hij
        · simpa [mul_comm] using hxx j i hji
  · simp [Finset.card_insert_of_notMem ha_s, s]
