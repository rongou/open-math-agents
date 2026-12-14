import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R2
import Mathlib

/-! Double counting incidences and bounding the pencil of four-point lines through a point. -/

namespace E101W47485H2
open EuclideanGeometry Finset
open scoped Classical

lemma line_eq_of_mem_lwp4 {S : Set (EuclideanSpace ℝ (Fin 2))}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 S)
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    line[ℝ, a, b] = L := by
  obtain ⟨⟨p, _, q, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hab

end E101W47485H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R2.H2 := by
  classical
  intro S A hA
  have hSL_card : ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    have hnc := (hA L hL).2
    have hset : ((S.filter (fun p => p ∈ L) : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) = (L : Set _) ∩ (S : Set _) := by
      ext x; simp [and_comm]
    rw [← Set.ncard_coe_finset, hset]
    exact hnc
  refine ⟨?_, ?_⟩
  · simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have h4 : ∀ L ∈ A, (∑ p ∈ S, if p ∈ L then 1 else 0) = 4 := by
      intro L hL
      have h := hSL_card L hL
      rwa [Finset.card_filter] at h
    rw [Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro p hp
    let Ap := A.filter (fun L => p ∈ L)
    let F : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → Finset (EuclideanSpace ℝ (Fin 2)) :=
      fun L => (S.filter (fun q => q ∈ L)).erase p
    have hF_card : ∀ L ∈ Ap, (F L).card = 3 := by
      intro L hL
      obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
      dsimp [F]
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpL⟩), hSL_card L hLA]
    have hbi : (Ap.biUnion F).card = 3 * Ap.card := by
      rw [Finset.card_biUnion]
      · rw [Finset.sum_congr rfl hF_card, Finset.sum_const, smul_eq_mul, mul_comm]
      · intro L1 hL1 L2 hL2 hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        simp only [Ap, F, Finset.mem_coe, Finset.mem_erase, Finset.mem_filter] at hq1 hq2 hL1 hL2
        have e1 := E101W47485H2.line_eq_of_mem_lwp4 (hA L1 hL1.1) hL1.2 hq1.2.2 hq1.1.symm
        have e2 := E101W47485H2.line_eq_of_mem_lwp4 (hA L2 hL2.1) hL2.2 hq2.2.2 hq2.1.symm
        exact hne (e1.symm.trans e2)
    have hsub : Ap.biUnion F ⊆ S.erase p := by
      refine Finset.biUnion_subset.mpr fun L _ q hq => ?_
      simp only [F, Finset.mem_erase, Finset.mem_filter] at hq ⊢
      exact ⟨hq.1, hq.2.1⟩
    rw [← hbi, ← Finset.card_erase_of_mem hp]
    exact Finset.card_le_card hsub
