import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R1
open Finset

namespace E101P54990H1

open scoped BigOperators Classical

theorem h1_sol : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R1.H1 := by
  intro V U bad hsmall hpack
  classical
  let Bfam : Finset (Finset V) := U.powerset.filter (fun E => bad E)
  let Pfam : Finset (Finset (Finset V)) :=
    Bfam.powerset.filter (fun M => (M : Set (Finset V)).Pairwise Disjoint)
  have hP_ne : Pfam.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, ?_⟩⟩
    simp
  obtain ⟨M, hMP, hMmax⟩ := exists_max_image Pfam card hP_ne
  obtain ⟨hMB_pow, hMdisj⟩ := mem_filter.mp hMP
  have hMB : M ⊆ Bfam := mem_powerset.mp hMB_pow
  have hMU : ∀ E ∈ M, E ⊆ U ∧ bad E := by
    intro E hE
    obtain ⟨hEU, hbadE⟩ := mem_filter.mp (hMB hE)
    exact ⟨mem_powerset.mp hEU, hbadE⟩
  have h6M : 6 * M.card ≤ U.card := hpack M hMdisj hMU
  let W : Finset V := M.biUnion id
  let T : Finset V := U \ W
  have hWcard : W.card ≤ 3 * M.card := by
    calc
      W.card ≤ ∑ E ∈ M, E.card := card_biUnion_le
      _ ≤ ∑ _E ∈ M, 3 := sum_le_sum (fun E hE => (hsmall E (hMU E hE).2).2)
      _ = 3 * M.card := by simp [Nat.mul_comm]
  have hU_le : U.card ≤ T.card + W.card := by
    have hsub : U ⊆ T ∪ W := by
      intro x hx
      by_cases hxW : x ∈ W
      · exact mem_union_right _ hxW
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxW⟩)
    exact (card_le_card hsub).trans (card_union_le T W)
  refine ⟨T, sdiff_subset, by omega, ?_⟩
  intro E hET hbadE
  have hEU : E ⊆ U := hET.trans sdiff_subset
  have hEB : E ∈ Bfam := mem_filter.mpr ⟨mem_powerset.mpr hEU, hbadE⟩
  have hEdisjW : Disjoint E W := by
    rw [disjoint_left]
    intro x hxE hxW
    exact (mem_sdiff.mp (hET hxE)).2 hxW
  have hEnotM : E ∉ M := by
    intro hEM
    obtain ⟨x, hxE⟩ := (hsmall E hbadE).1
    have hxW : x ∈ W := mem_biUnion.mpr ⟨E, hEM, hxE⟩
    exact disjoint_left.mp hEdisjW hxE hxW
  have hdisj_all : ∀ F ∈ M, Disjoint E F := by
    intro F hFM
    refine hEdisjW.mono_right ?_
    intro x hxF
    exact mem_biUnion.mpr ⟨F, hFM, hxF⟩
  have hins_sub : insert E M ⊆ Bfam := insert_subset hEB hMB
  have hins_disj : ((insert E M : Finset (Finset V)) : Set (Finset V)).Pairwise Disjoint := by
    intro A hA B hB hAB
    rcases mem_insert.mp (mem_coe.mp hA) with rfl | hAM <;>
      rcases mem_insert.mp (mem_coe.mp hB) with rfl | hBM
    · exact (hAB rfl).elim
    · exact hdisj_all B hBM
    · exact (hdisj_all A hAM).symm
    · exact hMdisj hAM hBM hAB
  have hins_mem : insert E M ∈ Pfam :=
    mem_filter.mpr ⟨mem_powerset.mpr hins_sub, hins_disj⟩
  have hle := hMmax (insert E M) hins_mem
  rw [card_insert_of_notMem hEnotM] at hle
  omega

end E101P54990H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R1.H1 :=
  E101P54990H1.h1_sol
