import OMAReductions.R_mse_1688329_R1_H2_R1
import Mathlib
open Finset

private theorem four {V : Type} (G : SimpleGraph V) {v a w b : V}
    (ha : G.Adj v a) (haw : G.Adj a w) (hb : G.Adj v b) (hbw : G.Adj b w)
    (hab : a ≠ b) (hw : w ≠ v) : OMA.S_mse_1688329.HasPowerOfTwoCycle G := by
  let c : G.Walk v v := .cons ha (.cons haw (.cons hbw.symm (.cons hb.symm .nil)))
  refine ⟨v,c,2,?_,rfl⟩
  apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨?_,by change 3 ≤ 4; decide⟩
  simp [c,SimpleGraph.Walk.isPath_def,ha.ne.symm,haw.ne,hb.ne.symm,hbw.ne.symm,hab,hw]

theorem OMA.solution : OMA.R_mse_1688329_R1_H2_R1.H1 := by
  intro V _ _ G _ v h
  classical
  by_contra no
  let S u := (G.neighborFinset u).erase v
  have hdis : (↑(G.neighborFinset v) : Set V).PairwiseDisjoint S := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro w hwa hwb
    obtain ⟨hw,haw⟩ := mem_erase.mp hwa
    obtain ⟨_,hbw⟩ := mem_erase.mp hwb
    exact no (four G ((G.mem_neighborFinset _ _).mp ha) ((G.mem_neighborFinset _ _).mp haw)
      ((G.mem_neighborFinset _ _).mp hb) ((G.mem_neighborFinset _ _).mp hbw) hab hw)
  have hsub : (G.neighborFinset v).biUnion S ⊆ univ.erase v := by
    intro w hw
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hw
    exact mem_erase.mpr ⟨(mem_erase.mp hu).1,mem_univ _⟩
  have hle := card_le_card hsub
  rw [card_biUnion hdis, card_erase_of_mem (mem_univ _),card_univ] at hle
  apply h.not_ge
  calc
    _ = ∑ u ∈ G.neighborFinset v, (S u).card := by
      apply sum_congr rfl
      intro u hu
      have hv : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr ((G.mem_neighborFinset v u).mp hu).symm
      rw [show (S u).card = (G.neighborFinset u).card - 1 from card_erase_of_mem hv]
      rfl
    _ ≤ _ := hle
