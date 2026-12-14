import OMAReductions.R_erdos_132_R2_H1_R1_H2_R1

/-!
Two-center case of Erdős and Pach's distance question, reduction receipt #23371.
The common-neighbor estimate is the circle-intersection lemma of the merged
ancestor erdos-132.R2 (commit b0fc38ad57). Removing the centers leaves room for two repeated neighbors.
-/

theorem OMA.solution : OMA.R_erdos_132_R2_H1_R1_H2_R1.H1 := by
  classical
  intro A d u v hu hv huv huvDist hd hcover
  let N (c : EuclideanSpace ℝ (Fin 2)) := A.filter (fun x => dist x c = d)
  let star (c : EuclideanSpace ℝ (Fin 2)) := ({c} ×ˢ N c) ∪ (N c ×ˢ {c})
  have hstar (c : EuclideanSpace ℝ (Fin 2)) : (star c).card ≤ 2 * (N c).card := by
    simpa [star, two_mul] using Finset.card_union_le ({c} ×ˢ N c) (N c ×ˢ {c})
  have hc : ({u, v} : Finset _) ⊆ A := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hu
    · exact (Finset.mem_singleton.mp hx) ▸ hv
  have hsize := Finset.card_sdiff_add_card_eq_card hc
  rw [Finset.card_pair huv] at hsize
  have hrev : dist v u ≠ d := by rwa [dist_comm]
  have hzero : (0 : ℝ) ≠ d := ne_of_lt hd
  have hneigh : N u ∪ N v ⊆ A \ {u,v} := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter, N] at hx
    refine Finset.mem_sdiff.mpr ⟨hx.elim And.left And.left, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl) <;> simp_all
  have hover : (N u ∩ N v).card ≤ 2 := by
    have hsub : N u ∩ N v ⊆ A.filter (fun x => dist x u = d ∧ dist x v = d) := by
      intro x hx
      simp_all [N]
    exact (Finset.card_le_card hsub).trans
      (OMA.R_erdos_132_R2.card_circle_inter_le_two A u v huv d d)
  have hboth := Finset.card_union_add_card_inter (N u) (N v)
  have hunion := Finset.card_le_card hneigh
  have hsum : (N u).card + (N v).card ≤ A.card := by omega
  let F := A.offDiag.filter (fun p => dist p.1 p.2 = d)
  have edges : F ⊆ star u ∪ star v := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hxy, he⟩ := Finset.mem_filter.mp hxy
    obtain ⟨hx,hy,hne⟩ := Finset.mem_offDiag.mp hxy
    have he' : dist y x = d := (dist_comm y x).trans he
    by_cases hxC : x ∈ ({u,v} : Finset _)
    · rcases Finset.mem_insert.mp hxC with rfl | h
      · simp [star, N, hy, he']
      · obtain rfl := Finset.mem_singleton.mp h
        simp [star, N, hy, he']
    by_cases hyC : y ∈ ({u,v} : Finset _)
    · rcases Finset.mem_insert.mp hyC with rfl | h
      · simp [star, N, hx, he]
      · obtain rfl := Finset.mem_singleton.mp h
        simp [star, N, hx, he]
    exact (hcover (Finset.mem_image.mpr ⟨(x,y), Finset.mem_offDiag.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hx,hxC⟩, Finset.mem_sdiff.mpr ⟨hy,hyC⟩, hne⟩, he⟩)).elim
  have hcount := (Finset.card_le_card edges).trans (Finset.card_union_le _ _)
  change F.card / 2 ≤ A.card
  have hu' := hstar u
  have hv' := hstar v
  omega
