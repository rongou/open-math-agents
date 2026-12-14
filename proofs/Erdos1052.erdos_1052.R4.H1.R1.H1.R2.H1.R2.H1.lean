import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H1_R2

/-! Greedily extract disjoint edges from a descending map. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H1_R2.H1 := by
  classical
  intro S f
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro h
    by_cases hn : S.Nonempty
    · let p := S.max' hn
      have hp : p ∈ S := S.max'_mem hn
      have hlt := h p hp
      let R := S.filter (fun x => x ≠ f p ∧ f x ≠ f p)
      have hR : R ⊆ S := Finset.filter_subset _ _
      have hpr : p ∉ R := by simp [R]
      have hsub : R ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨hR, fun he => hpr (he ▸ hp)⟩
      obtain ⟨T, ht, hi, hd, hc⟩ := ih R hsub (fun x hx => h x (hR hx))
      have spec {x} (hx : x ∈ T) : x ≠ f p ∧ f x ≠ f p := (Finset.mem_filter.mp (ht hx)).2
      have below {x} (hx : x ∈ T) : f x < p :=
        lt_of_lt_of_le (h x (hR (ht hx))) (S.le_max' x (hR (ht hx)))
      refine ⟨insert p T, Finset.insert_subset hp (ht.trans hR), ?_, ?_, ?_⟩
      · intro x hx y hy he
        rcases Finset.mem_insert.mp hx with rfl | hx <;>
          rcases Finset.mem_insert.mp hy with rfl | hy
        · rfl
        · exact False.elim ((spec hy).2 he.symm)
        · exact False.elim ((spec hx).2 he)
        · exact hi hx hy he
      · apply Finset.disjoint_left.mpr
        intro x hx hf
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hf
        rcases Finset.mem_insert.mp hy with rfl | hy
        · rcases Finset.mem_insert.mp hx with he | hx
          · exact hlt.ne he
          · exact (spec hx).1 rfl
        · rcases Finset.mem_insert.mp hx with he | hx
          · exact (below hy).ne he
          · exact Finset.disjoint_left.mp hd hx (Finset.mem_image_of_mem f hy)
      · have cover : S.image f ⊆ insert (f p) (insert (f (f p)) (R.image f)) := by
          intro z hz
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
          by_cases he : x = f p
          · simp [he]
          by_cases he' : f x = f p
          · simp [he']
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hx, he, he'⟩)))
        have := Finset.card_le_card cover
        have := Finset.card_insert_le (f p) (insert (f (f p)) (R.image f))
        have := Finset.card_insert_le (f (f p)) (R.image f)
        rw [Finset.card_insert_of_notMem (fun hx => hpr (ht hx))]
        omega
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hn
      exact ⟨∅, by simp, by simp, by simp, by simp⟩
