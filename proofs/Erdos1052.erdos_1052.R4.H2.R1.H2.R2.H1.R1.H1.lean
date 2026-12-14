import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H1_R1.H1 := by
  classical
  intro S f
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hn
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨∅, by simp⟩
    let U := S.filter (fun x => x ≠ a ∧ x ≠ f a ∧ f x ≠ a ∧ f x ≠ f a)
    have hu : U ⊆ S := Finset.filter_subset _ _
    have hout : a ∉ U := by simp [U]
    have hlt : U ⊂ S := Finset.ssubset_iff_subset_ne.mpr
      ⟨hu, fun he => hout (he ▸ ha)⟩
    obtain ⟨T, ht, hi, hd, hc⟩ := ih U hlt (fun q hq => hn q (hu hq))
    have good {x} (hx : x ∈ T) : x ≠ a ∧ x ≠ f a ∧ f x ≠ a ∧ f x ≠ f a := (Finset.mem_filter.mp (ht hx)).2
    refine ⟨insert a T, Finset.insert_subset ha (ht.trans hu), ?_, ?_, ?_⟩
    · intro x hx y hy he
      change x ∈ insert a T at hx
      change y ∈ insert a T at hy
      rcases Finset.mem_insert.mp hx with ex | tx <;>
        rcases Finset.mem_insert.mp hy with ey | ty
      · exact ex.trans ey.symm
      · exact False.elim ((good ty).2.2.2 (ex ▸ he.symm))
      · exact False.elim ((good tx).2.2.2 (ey ▸ he))
      · exact hi tx ty he
    · apply Finset.disjoint_left.mpr
      intro x hx hximg
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hximg
      rcases Finset.mem_insert.mp hy with rfl | hy
      · rcases Finset.mem_insert.mp hx with he | hm
        · exact hn _ ha he
        · exact (good hm).2.1 rfl
      · rcases Finset.mem_insert.mp hx with he | hm
        · exact (good hy).2.2.1 he
        · exact Finset.disjoint_left.mp hd hm (Finset.mem_image_of_mem f hy)
    · have hcover : S.image f ⊆ insert a (insert (f a) (insert (f (f a)) (U.image f))) := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        by_cases h : x = a
        · simp [h]
        by_cases k : x = f a
        · simp [k]
        by_cases l : f x = a
        · simp [l]
        by_cases m : f x = f a
        · simp [m]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f
            (Finset.mem_filter.mpr ⟨hx, h, k, l, m⟩))))
      have bound := Finset.card_le_card hcover
      have b₁ := Finset.card_insert_le a (insert (f a) (insert (f (f a)) (U.image f)))
      have b₂ := Finset.card_insert_le (f a) (insert (f (f a)) (U.image f))
      have b₃ := Finset.card_insert_le (f (f a)) (U.image f)
      rw [Finset.card_insert_of_notMem (fun h => hout (ht h))]
      omega
