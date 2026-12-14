import OMAReductions.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1_H2_R2

-- Credit: @longvvy

open OMA.S_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques

theorem OMA.solution :
    OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1_H2_R2.H2 := by
  classical
  intro V _ k C f hcard hcov huniq hf
  let IsShared (v : V) : Prop := ∃ a b : Fin k, a ≠ b ∧ v ∈ C a ∧ v ∈ C b
  let S (i : Fin k) : Finset V := (C i).filter IsShared
  let P (i : Fin k) : Finset V := (C i).filter (fun v => ¬ IsShared v)
  let used (i : Fin k) : Finset (Fin k) := (S i).image f
  let avail (i : Fin k) : Finset (Fin k) := Finset.univ \ used i
  have hS_inj (i : Fin k) : Set.InjOn f (S i : Set V) := by
    intro x hx y hy hxy
    simp only [S, Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
    exact hf i hx hy hxy
  have hcard_eq (i : Fin k) : (P i).card = (avail i).card := by
    have hsum : (S i).card + (P i).card = (C i).card := Finset.card_filter_add_card_filter_not _
    have hused : (used i).card = (S i).card := Finset.card_image_of_injOn (hS_inj i)
    have havail : (avail i).card = k - (used i).card := by
      dsimp only [avail]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hC := hcard i
    omega
  let e (i : Fin k) : P i ≃ avail i := Finset.equivOfCardEq (hcard_eq i)
  let c (v : V) : Fin k :=
    if h : IsShared v then f v
    else
      let i := Classical.choose (hcov v)
      have hv : v ∈ P i := Finset.mem_filter.mpr ⟨Classical.choose_spec (hcov v), h⟩
      (e i ⟨v, hv⟩).val
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro u v huv hc
  have hne : u ≠ v := huv.ne
  have hrel : (∃ i, u ∈ C i ∧ v ∈ C i) ∨ (∃ i, v ∈ C i ∧ u ∈ C i) := huv.2
  have hex : ∃ i, u ∈ C i ∧ v ∈ C i := by
    rcases hrel with h | ⟨i, hvi, hui⟩
    · exact h
    · exact ⟨i, hui, hvi⟩
  obtain ⟨i, hui, hvi⟩ := hex
  have hc_priv (w : V) (hw : ¬ IsShared w) (hwi : w ∈ C i) :
      ∃ (hwP : w ∈ P i), c w = (e i ⟨w, hwP⟩).val := by
    have hwP : w ∈ P i := Finset.mem_filter.mpr ⟨hwi, hw⟩
    refine ⟨hwP, ?_⟩
    have hchoose : Classical.choose (hcov w) = i :=
      huniq w (Classical.choose (hcov w)) i hw (Classical.choose_spec (hcov w)) hwi
    have hsub : ∀ j (hj : j = i) (hwj : w ∈ P j),
        (e j ⟨w, hwj⟩).val = (e i ⟨w, hj ▸ hwj⟩).val := by
      rintro j rfl hwj; rfl
    simp only [c, dif_neg hw]
    exact hsub _ hchoose _
  by_cases hu : IsShared u <;> by_cases hv : IsShared v
  · have hcu : c u = f u := dif_pos hu
    have hcv : c v = f v := dif_pos hv
    rw [hcu, hcv] at hc
    exact hne (hf i ⟨hui, hu⟩ ⟨hvi, hv⟩ hc)
  · have hcu : c u = f u := dif_pos hu
    obtain ⟨hvP, hcv⟩ := hc_priv v hv hvi
    have hmem_used : c u ∈ used i := by
      rw [hcu]
      exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hui, hu⟩, rfl⟩
    have hmem_avail : c v ∈ avail i := by
      rw [hcv]
      exact (e i ⟨v, hvP⟩).property
    rw [hc] at hmem_used
    exact (Finset.mem_sdiff.mp hmem_avail).2 hmem_used
  · have hcv : c v = f v := dif_pos hv
    obtain ⟨huP, hcu⟩ := hc_priv u hu hui
    have hmem_used : c v ∈ used i := by
      rw [hcv]
      exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvi, hv⟩, rfl⟩
    have hmem_avail : c u ∈ avail i := by
      rw [hcu]
      exact (e i ⟨u, huP⟩).property
    rw [← hc] at hmem_used
    exact (Finset.mem_sdiff.mp hmem_avail).2 hmem_used
  · obtain ⟨huP, hcu⟩ := hc_priv u hu hui
    obtain ⟨hvP, hcv⟩ := hc_priv v hv hvi
    rw [hcu, hcv] at hc
    have heq := (e i).injective (Subtype.ext hc)
    exact hne (congrArg Subtype.val heq)
