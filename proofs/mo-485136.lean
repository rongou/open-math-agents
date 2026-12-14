import OMAStatements.S_mo_485136

theorem OMA.solution : type_of% @OMA.S_mo_485136.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro α _ n hodd p hss
    rcases hss with ⟨_, x, hx⟩
    rcases hodd with ⟨k, rfl⟩
    omega
  · intro α _ _ m hm
    refine ⟨?_, ?_⟩
    · rcases exists_pair_ne α with ⟨a, b, hab⟩
      let p : Fin (2 * m) → α := fun i => if i.1 < m then a else b
      have hcard_a : (Finset.univ.filter (fun i : Fin (2 * m) => p i = a)).card = m := by
        have hfilt : Finset.univ.filter (fun i : Fin (2 * m) => p i = a) =
            Finset.univ.filter (fun i : Fin (2 * m) => i.1 < m) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, p]
          split_ifs with h
          · simp [h]
          · simp [h, Ne.symm hab]
        rw [hfilt]
        have heq : (Finset.univ.filter (fun i : Fin (2 * m) => i.1 < m)) =
            (Finset.univ : Finset (Fin m)).map
              ⟨fun j : Fin m => (⟨j.1, by omega⟩ : Fin (2 * m)),
                fun j₁ j₂ h => Fin.ext (congrArg (Fin.val : Fin (2 * m) → ℕ) h)⟩ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · intro hi
            exact ⟨⟨i.1, hi⟩, rfl⟩
          · rintro ⟨j, rfl⟩
            exact j.2
        rw [heq, Finset.card_map, Finset.card_fin]
      have hcard_b : (Finset.univ.filter (fun i : Fin (2 * m) => p i = b)).card = m := by
        have hdisj : Disjoint (Finset.univ.filter (fun i : Fin (2 * m) => p i = a))
            (Finset.univ.filter (fun i : Fin (2 * m) => p i = b)) := by
          rw [Finset.disjoint_filter]
          intro i _ ha hb
          exact hab (ha.symm.trans hb)
        have hunion : Finset.univ.filter (fun i : Fin (2 * m) => p i = a) ∪
            Finset.univ.filter (fun i : Fin (2 * m) => p i = b) = Finset.univ := by
          ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, p]
          split_ifs <;> simp
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_fin, hcard_a] at hsum
        omega
      refine ⟨p, ?_, a, by omega⟩
      intro x
      by_cases hxa : x = a
      · subst hxa; omega
      · by_cases hxb : x = b
        · subst hxb; omega
        · have hempty : Finset.univ.filter (fun i : Fin (2 * m) => p i = x) = ∅ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, p]
            split_ifs
            · exact Ne.symm hxa
            · exact Ne.symm hxb
          rw [hempty, Finset.card_empty]
          omega
    · intro p hss
      rcases hss with ⟨_, x, hx⟩
      refine ⟨Finset.univ.filter (fun i : Fin (2 * m) => p i = x), by omega, ?_⟩
      intro i hi j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact hi.trans hj.symm
  · intro m hm
    omega
