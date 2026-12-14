import OMAReductions.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R1

/-!
# Cherry-free trees of radius at most two are subdivided stars
-/

-- Credit: @longvvy

open SimpleGraph

/-- In a tree of radius at most two about c, every second-level vertex is a leaf. -/
private lemma leaf_of_two_steps {V : Type} {T : SimpleGraph V} (ht : T.IsTree)
    {c u w : V} (hr : ∀ v, T.dist c v ≤ 2) (hcu : T.Adj c u)
    (huw : T.Adj u w) (hw : w ≠ c) : ∀ x, T.Adj w x ↔ x = u := by
  intro x
  refine ⟨fun hwx => ?_, fun h => h.symm ▸ huw.symm⟩
  by_contra hxu
  have hcx : c ≠ x := by
    rintro rfl
    exact ht.dist_ne_of_adj c huw
      ((dist_eq_one_iff_adj.mpr hcu).trans (dist_eq_one_iff_adj.mpr hwx.symm).symm)
  -- A further neighbor would extend the unique path from c to length three.
  let p : T.Walk c x := Walk.cons hcu (Walk.cons huw (Walk.cons hwx Walk.nil))
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p, hcu.ne, hw.symm, hcx, huw.ne, Ne.symm hxu, hwx.ne]
  obtain ⟨q, hq, hlen⟩ := ht.connected.exists_path_of_dist c x
  have hle : p.length ≤ 2 := by
    rw [(ht.existsUnique_path c x).unique hp hq, hlen]
    exact hr x
  simp [p] at hle

theorem OMA.solution :
    OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2_H2_R1.H1 := by
  intro V _ _ T _ ht _ hcherry _ hnsub hrad
  obtain ⟨c, hr⟩ := hrad
  -- Two distinct children of u would now be leaves with the same neighbor.
  exfalso
  refine hnsub ⟨c, hr, ?_⟩
  intro u hcu a b ha hb hua hub
  by_contra hab
  exact hcherry a b u hab
    (leaf_of_two_steps ht hr hcu hua ha) (leaf_of_two_steps ht hr hcu hub hb)
