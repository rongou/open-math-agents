import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H3_R3

/-!
A line in `linesWithPointsFor 4` meets `S` in exactly four points, so the
finset of those points has cardinality 4.
-/

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H3_R3.H1 := by
  intro S _ T' hL e he
  let L := line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]
  have h2 : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := (hL e he).2
  rw [show ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ↑(S.filter fun p => p ∈ L) by
      ext
      simp [and_comm],
    Set.ncard_coe_finset] at h2
  simpa [L] using h2
