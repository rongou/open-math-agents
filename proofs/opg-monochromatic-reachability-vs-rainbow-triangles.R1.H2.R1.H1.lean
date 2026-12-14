import OMAReductions.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1_H2_R1

-- Original proof by @Value-DD. A backward arc strictly
-- enlarges the out-neighborhood in a tournament without directed triangles.
open Finset

theorem OMA.solution : OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1_H2_R1.H1 := by
  classical
  intro V _ _ G col hT _ hno
  let N (v : V) := univ.filter (G.Adj v)
  obtain ⟨v, -, hv⟩ := exists_max_image univ (fun v => (N v).card) univ_nonempty
  right
  refine ⟨v, fun w hw => ⟨col v w, Relation.TransGen.single ⟨?_, rfl⟩⟩⟩
  by_contra h
  have e := (hT.2 w v hw).2 h
  have hsub : N v ⊆ N w := by
    intro x hx
    have f := (mem_filter.mp hx).2
    have xw : x ≠ w := fun he => h (he ▸ f)
    exact mem_filter.mpr ⟨mem_univ _, by
      by_contra g
      exact hno ⟨w, v, x, e, f, (hT.2 x w xw).2 g⟩⟩
  have hlt : N v ⊂ N w := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun eq => by
    have he : v ∈ N w := mem_filter.mpr ⟨mem_univ _, e⟩
    rw [← eq] at he
    exact hT.1 v (mem_filter.mp he).2⟩
  exact (card_lt_card hlt).not_ge (hv w (mem_univ _))
