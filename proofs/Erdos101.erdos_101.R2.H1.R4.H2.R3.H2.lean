import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R3.H2 := by
  classical
  intro m δ hδ
  cases m with
  | zero =>
    refine ⟨δ, hδ, ?_⟩
    intro V U P hV hU hw
    have hpos : (0 : ℝ) < U.card := lt_of_lt_of_le (by positivity) hU
    obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < U.card by exact_mod_cast hpos)
    obtain ⟨i, _⟩ := hw e he
    exact Fin.elim0 i
  | succ n =>
    let C := Fin (n+1) × Fin (n+1) × Fin (n+1)
    let colors : Finset C := Finset.univ
    have hc : colors.Nonempty := ⟨(0,0,0), Finset.mem_univ _⟩
    have hcpos : (0 : ℝ) < colors.card := by exact_mod_cast Finset.card_pos.mpr hc
    refine ⟨δ / colors.card, div_pos hδ hcpos, ?_⟩
    intro V U P _ hU hw
    let fiber (c : C) := U.filter (fun e => P e c.1 c.2.1 c.2.2)
    obtain ⟨c, _, hmax⟩ := colors.exists_max_image (fun t => (fiber t).card) hc
    have cover : U ⊆ colors.biUnion fiber := by
      intro e he
      obtain ⟨i,j,k,h⟩ := hw e he
      exact Finset.mem_biUnion.mpr ⟨(i,j,k), Finset.mem_univ _, Finset.mem_filter.mpr ⟨he,h⟩⟩
    have bound : U.card ≤ colors.card * (fiber c).card := calc
      U.card ≤ (colors.biUnion fiber).card := Finset.card_le_card cover
      _ ≤ ∑ t ∈ colors, (fiber t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ colors, (fiber c).card := Finset.sum_le_sum hmax
      _ = _ := by simp
    refine ⟨c.1,c.2.1,c.2.2,fiber c,Finset.filter_subset _ _,?_,fun _ he => (Finset.mem_filter.mp he).2⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ hcpos, mul_comm ((fiber c).card : ℝ)]
    exact hU.trans (by exact_mod_cast bound)
