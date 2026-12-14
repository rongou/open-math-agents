import OMAStatements.S_mo_239355
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_239355.main := by
  classical
  constructor
  · intro X R h
    obtain ⟨m, hm, hmin⟩ := Nat.findX (p := fun m => ∃ n : ℕ, (R n).card = m)
      ⟨(R 0).card, 0, rfl⟩
    obtain ⟨i, hi⟩ := hm
    refine ⟨i, fun j hj => ?_⟩
    apply eq_of_subset_of_card_le (h hj)
    have hn : ¬ (R j).card < m := fun hlt => hmin _ hlt ⟨j,rfl⟩
    omega
  · intro k
    let diag := (univ : Finset (Fin 2 × Fin 2)).filter fun p => p.1=p.2
    let R n := if n ≤ k then univ else diag
    refine ⟨R, ?_, ?_, fun j hj => if_pos hj, ?_⟩
    · intro i j hij
      by_cases hi : i ≤ k
      · simp [R,hi]
      · have hj : ¬ j ≤ k := fun h => hi (hij.trans h)
        simp [R,hi,hj]
    · intro n
      by_cases hn : n ≤ k
      · simp only [R, if_pos hn, mem_univ]
        exact ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
      · simp only [R, if_neg hn, diag, mem_filter, mem_univ, true_and]
        exact ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
    · have hk : ¬ k+1 ≤ k := by omega
      have hx : ((0,1) : Fin 2 × Fin 2) ∉ diag := by simp [diag]
      intro h
      apply hx
      have h' : diag = univ := by simpa [R,hk] using h
      rw [h']
      exact mem_univ _