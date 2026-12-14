import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H3_R1

-- Step Erdos101.erdos_101.R3.H2.R12.H2.R2.H3.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R12.H2.R2.H3.R1
-- Credit: @MatEE404
-- H1 := a point p of S lies on k chosen four-point lines, then at least 3k points q of S have
-- line[p,q] among the chosen lines.
-- Proof: every chosen line through p meets S in exactly four points, three of them other than p,
-- and for each such q the line through p and q is that line. A point q determines line[p,q],
-- so these triples are disjoint for distinct lines; the union of the triples lies in the set.

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H3_R1.H1 := by
  classical
  intro S F p hpS _hnc hF
  let tr : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun x => x ∈ L)).erase p
  have hline : ∀ L ∈ F, ∀ x y : ℝ², x ∈ L → y ∈ L → x ≠ y → line[ℝ, x, y] = L := by
    intro L hL x y hx hy hxy
    obtain ⟨⟨a, ha, b, hb, hab, hLab⟩, _⟩ := hF L hL
    rw [← hLab] at hx hy ⊢
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hxy
  have hcard : ∀ L ∈ F.filter (fun L => p ∈ L), (tr L).card = 3 := by
    intro L hL
    rw [Finset.mem_filter] at hL
    have h4 : (S.filter (fun x => x ∈ L)).card = 4 := by
      have hco : ((S.filter (fun x => x ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
        ext x
        simp [and_comm]
      rw [← Set.ncard_coe_finset, hco]
      exact (hF L hL.1).2
    have hp : p ∈ S.filter (fun x => x ∈ L) := Finset.mem_filter.2 ⟨hpS, hL.2⟩
    simp only [tr]
    rw [Finset.card_erase_of_mem hp, h4]
  have hsub : (F.filter (fun L => p ∈ L)).biUnion tr ⊆
      S.filter (fun q => p ≠ q ∧ line[ℝ, p, q] ∈ F) := by
    intro q hq
    obtain ⟨L, hL, hqL⟩ := Finset.mem_biUnion.1 hq
    rw [Finset.mem_filter] at hL
    simp only [tr, Finset.mem_erase, Finset.mem_filter] at hqL
    refine Finset.mem_filter.2 ⟨hqL.2.1, fun h => hqL.1 h.symm, ?_⟩
    rw [hline L hL.1 p q hL.2 hqL.2.2 (fun h => hqL.1 h.symm)]
    exact hL.1
  have hdisj : Set.PairwiseDisjoint (↑(F.filter (fun L => p ∈ L)) : Set (AffineSubspace ℝ ℝ²)) tr := by
    intro L₁ h₁ L₂ h₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq1 hq2
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at h₁ h₂
    simp only [tr, Finset.mem_erase, Finset.mem_filter] at hq1 hq2
    apply hne
    rw [← hline L₁ h₁.1 p q h₁.2 hq1.2.2 (fun h => hq1.1 h.symm),
      hline L₂ h₂.1 p q h₂.2 hq2.2.2 (fun h => hq2.1 h.symm)]
  have := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul] at this
  linarith
