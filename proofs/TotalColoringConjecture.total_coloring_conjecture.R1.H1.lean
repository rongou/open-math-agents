import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1

/-! Maximum-degree-one total colouring, following @Raimo33 (#19019). -/

open SimpleGraph Finset in
theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1.H1 := by
  classical
  intro V _ _ G _ h
  let e := Fintype.equivFin V
  let lower (v : V) := ∃ w, G.Adj v w ∧ e w < e v
  have side {v w} (hvw : G.Adj v w) : lower v ↔ e w < e v := by
    refine ⟨?_, fun h => ⟨w, hvw, h⟩⟩
    rintro ⟨u, hu, hlt⟩
    have hdeg := (G.degree_le_maxDegree v).trans h
    rw [← card_neighborFinset_eq_degree, card_le_one] at hdeg
    rwa [hdeg u (by simpa) w (by simpa)] at hlt
  let vertex (v : V) : Fin (G.maxDegree + 2) :=
    if lower v then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have val (v) : (vertex v).val = if lower v then 1 else 0 := by
    simp [vertex, apply_ite]
  refine Nat.sInf_le ⟨Sum.elim vertex (fun _ => ⟨G.maxDegree + 1, by omega⟩), ?_, ?_, ?_⟩
  · intro v w h' eq
    have ne : e v ≠ e w := fun hvw => h'.ne (e.injective hvw)
    have eq' : (vertex v).val = (vertex w).val := congrArg Fin.val eq
    simp only [val, side h', side h'.symm] at eq'
    split_ifs at eq' <;> omega
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hn ⟨v, hva, hvb⟩ -
    have hdeg := (G.degree_le_maxDegree v).trans h
    rw [← G.card_incidenceFinset_eq_degree, card_le_one] at hdeg
    exact hn (Subtype.ext (hdeg a (G.mem_incidenceFinset _ _ |>.2 ⟨ha, hva⟩)
      b (G.mem_incidenceFinset _ _ |>.2 ⟨hb, hvb⟩)))
  · rintro v ⟨a, ha⟩ hv eq
    have hpos := card_pos.mpr ⟨a, (G.mem_incidenceFinset _ _).2 ⟨ha, hv⟩⟩
    rw [G.card_incidenceFinset_eq_degree] at hpos
    have := hpos.trans_le (G.degree_le_maxDegree v)
    have eq' : (vertex v).val = G.maxDegree + 1 := congrArg Fin.val eq
    rw [val] at eq'
    split_ifs at eq' <;> omega
