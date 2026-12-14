import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/proofs/Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R3.H3.R2.H3.lean (via LTS Wiki)

-- Step Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R3.H3.R2.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R3.H3.R2
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2_H3

open EuclideanGeometry 
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2.H3 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2.H3
  intro S T' hinj p
  have hinj' : Set.InjOn (fun t : S × S × S => t.2.1) ↑(T'.filter (fun t => t.1 = p)) := by
    intro t ht t' ht' h
    have hts := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
    have hts' := Finset.mem_filter.mp (Finset.mem_coe.mp ht')
    apply hinj (Finset.mem_coe.mpr hts.1) (Finset.mem_coe.mpr hts'.1)
    simp only at h ⊢
    rw [hts.2, hts'.2, h]
  calc (T'.filter (fun t => t.1 = p)).card ≤ (Finset.univ : Finset S).card := by
        first
          | exact Finset.card_le_card_of_injOn (fun t => t.2.1) (fun t _ => Finset.mem_univ _) hinj'
          | exact Finset.card_le_card_of_injOn (fun t => t.2.1) (fun t _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj'
    _ = S.card := by simp

end ODStep_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2_H3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2.H3 := ODStep_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R3_H3_R2_H3.leaf
