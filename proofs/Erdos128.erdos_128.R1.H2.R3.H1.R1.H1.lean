import OMAReductions.R_Erdos128_erdos_128_R1_H2_R3_H1_R1

-- Step Erdos128.erdos_128.R1.H2.R3.H1.R1.H1
-- Credit: @shingokmg
-- Method: an edge between two neighbours of v would close the triangle {v, x, y}.

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1.H1 := by
  classical
  intro V _ G hG v x y hx hy hxy hadj
  exact hG {v, x, y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hx, hy, hadj⟩)
