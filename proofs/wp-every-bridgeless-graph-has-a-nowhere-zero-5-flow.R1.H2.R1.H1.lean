import OMAReductions.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R1

-- Credit: @mrcoven94

theorem OMA.solution : OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R1.H1 := by
  classical
  intro V _ G hcard hb _
  by_cases hempty : ∀ u v, ¬ G.Adj u v
  · exact ⟨fun _ _ => 0, by simp, by simp, fun u v h => (hempty u v h).elim, by simp⟩
  push Not at hempty
  obtain ⟨u, v, huv⟩ := hempty

  -- The first step after deleting an edge gives its endpoint a second neighbor.
  have extendAdj {a b c : V} (hab : G.Adj a b) (hac : a ≠ c) : G.Adj a c := by
    have hnb := hb s(a, b) hab
    rw [SimpleGraph.isBridge_iff, not_not] at hnb
    obtain ⟨p⟩ := hnb
    obtain ⟨had, hdel⟩ := SimpleGraph.deleteEdges_adj.mp (p.adj_snd (p.not_nil_of_ne hab.ne))
    have hbd : b ≠ p.snd := fun h => hdel (by simp [← h])
    have hall : ({a, b, p.snd} : Finset V) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [hcard, Finset.card_triple_eq_three_iff]
      exact ⟨hab.ne, had.ne, hbd⟩
    have hc := Finset.mem_univ c
    rw [← hall, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact (hac rfl).elim
    · exact hab
    · exact had
  have complete {x y : V} (hxy : x ≠ y) : G.Adj x y := by
    by_cases hux : u = x
    · subst x
      exact extendAdj huv hxy
    exact extendAdj (extendAdj huv hux).symm hxy

  let e : V ≃ Fin 3 := Fintype.equivFinOfCardEq hcard
  let f (i j : Fin 3) : ℤ := if j = i + 1 then 1 else if i = j + 1 then -1 else 0
  refine ⟨fun x y => f (e x) (e y), ?_, ?_, ?_, ?_⟩
  all_goals dsimp only
  · intro x y
    generalize e x = i, e y = j
    fin_cases i <;> fin_cases j <;> decide
  · intro x y h
    obtain rfl : x = y := of_not_not fun hxy => h (complete hxy)
    generalize e x = i
    fin_cases i <;> decide
  · intro x y h
    have hne := e.injective.ne h.ne
    revert hne
    generalize e x = i, e y = j
    fin_cases i <;> fin_cases j <;> decide
  · intro x
    rw [Fintype.sum_equiv e _ (f (e x)) (fun _ => rfl), Fin.sum_univ_three]
    generalize e x = i
    fin_cases i <;> decide
