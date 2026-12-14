import OMAReductions.R_Erdos101_erdos_101_R3_H2_R11_H2_R3_H2_R1

-- Step Erdos101.erdos_101.R3.H2.R11.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R11.H2.R3.H2.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H1 has the same text as hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R11.H2.R3.H2.R2, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos101.erdos_101.R3.H2.R11.H2.R3.H2.R2.H1.lean

/-! Count the lines determined by pairs of points with a common witness anchor. -/

open EuclideanGeometry
open scoped Classical
private lemma line_card (S : Finset ℝ²) (hcap : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 4 := by
  by_contra! h
  obtain ⟨U,hs,hn⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
  apply hcap (U : Set ℝ²) (Finset.coe_subset.mpr (hs.trans (Finset.filter_subset ..))) U.finite_toSet (by simpa using hn)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a,b -ᵥ a,?_⟩
  intro p hp
  obtain ⟨u,hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hs hp)).2
  exact ⟨u,hu.symm⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R3_H2_R1.H1 := by
  classical
  intro T A Q W F cap sub outside gen rich
  let sec (a b : ℝ²) := Q.filter (fun p => p ∈ line[ℝ,a,b] ∧ a ≠ b)
  let pts (a : ℝ²) := A.biUnion (sec a)
  have size a (ha : a ∈ A) b (hb : b ∈ A) : (sec a b).card ≤ 2 := by
    by_cases ne : a = b
    · simp [sec, ne]
    let U := T.filter (fun p => p ∈ line[ℝ,a,b])
    have incl : insert a (insert b (sec a b)) ⊆ U := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact Finset.mem_filter.mpr ⟨sub ha, left_mem_affineSpan_pair ..⟩
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact Finset.mem_filter.mpr ⟨sub hb, right_mem_affineSpan_pair ..⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (outside (Finset.mem_filter.mp hp).1)).1,
        (Finset.mem_filter.mp hp).2.1⟩
    have absent x (hx : x ∈ A) : x ∉ sec a b := fun h =>
      (Finset.mem_sdiff.mp (outside (Finset.mem_filter.mp h).1)).2 hx
    have bound := (Finset.card_le_card incl).trans (line_card T cap a b)
    rw [Finset.card_insert_of_notMem (by simpa [ne] using absent a ha),
      Finset.card_insert_of_notMem (absent b hb)] at bound
    omega
  have degree a (ha : a ∈ A) : (pts a).card ≤ A.card * 2 := calc
    _ ≤ ∑ b ∈ A, (sec a b).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ A, 2 := Finset.sum_le_sum (size a ha)
    _ = _ := by simp
  have witness p (hp : p ∈ Q) x (hx : x ∈ W p) : x ∈ A ∧ p ∈ pts x := by
    obtain ⟨a,ha,b,hb,c,hc,d,hd,hab,hcd,_,hpab,hpcd,hw⟩ := gen p hp
    rw [hw] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨ha, Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_filter.mpr ⟨hp,hpab,hab⟩⟩⟩
    · rw [Set.pair_comm] at hpab
      exact ⟨hb, Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr ⟨hp,hpab,hab.symm⟩⟩⟩
    · exact ⟨hc, Finset.mem_biUnion.mpr ⟨d,hd,Finset.mem_filter.mpr ⟨hp,hpcd,hcd⟩⟩⟩
    · rw [Set.pair_comm] at hpcd
      exact ⟨hd, Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_filter.mpr ⟨hp,hpcd,hcd.symm⟩⟩⟩
  let lines (a : ℝ²) := ((pts a) ×ˢ (pts a)).image (fun z => line[ℝ,z.1,z.2])
  apply le_trans (Finset.card_le_card (t := A.biUnion lines) ?_)
  · calc
      _ ≤ ∑ a ∈ A, (lines a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ A, (A.card * 2) * (A.card * 2) := by
        apply Finset.sum_le_sum
        intro a ha
        apply Finset.card_image_le.trans
        rw [Finset.card_product]
        exact Nat.mul_le_mul (degree a ha) (degree a ha)
      _ ≤ _ := by simp; nlinarith [Nat.zero_le (A.card ^ 3)]
  · intro L h
    simp only [Finset.mem_filter] at h
    obtain ⟨hF,p,hp,q,hq,hne,inter⟩ := h
    obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp inter
    obtain ⟨hl,hsub⟩ := rich L hF
    obtain ⟨ha,px⟩ := witness p (hsub (Finset.mem_filter.mpr hp)) x hx
    have qx := (witness q (hsub (Finset.mem_filter.mpr hq)) x hy).2
    refine Finset.mem_biUnion.mpr ⟨x,ha,Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨px,qx⟩,?_⟩⟩
    obtain ⟨⟨a,_,b,_,_,rfl⟩,_⟩ := hl
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp.2
      hq.2 hne
