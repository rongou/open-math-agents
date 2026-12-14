import OMAReductions.R_Erdos101_erdos_101_R2_H1_R6_H2_R2_H1_R1
import Mathlib

open Finset
open scoped Classical

/- Remove the union of a maximal matching. Its size is at most three
times the matching size, even if the forbidden triples repeat vertices. -/
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R2_H1_R1.H2 := by
  intro X _ T bad pack
  let edge (E : Finset X) := ∃ u ∈ T, ∃ v ∈ T, ∃ w ∈ T, E = {u,v,w} ∧ bad u v w
  let ok (M : Finset (Finset X)) := (∀ E ∈ M, edge E) ∧
    ∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint i j
  let pool := T.powerset.powerset.filter ok
  have ne : pool.Nonempty := ⟨∅,by simp [pool,ok]⟩
  obtain ⟨M,hm,maximal⟩ := exists_max_image pool card ne
  obtain ⟨sub,fe,pair⟩ := mem_filter.mp hm
  let cover := M.biUnion id
  have le : cover.card ≤ 3*M.card := by
    calc
      cover.card ≤ ∑ i ∈ M, (id i).card := card_biUnion_le
      _ ≤ ∑ _ ∈ M, 3 := by
        apply sum_le_sum
        intro i hi
        obtain ⟨u,_,v,_,w,_,rfl,_⟩ := fe i hi
        have a := card_insert_le u {v,w}
        have b := card_insert_le v {w}
        rw [card_singleton] at b
        dsimp
        omega
      _ = 3*M.card := by rw [sum_const,smul_eq_mul,mul_comm]
  have count := pack M fe pair
  have rem : T.card ≤ (T \ cover).card + cover.card := card_le_card_sdiff_add_card
  refine ⟨T \ cover,sdiff_subset,by omega,?_⟩
  intro u hu v hv w hw h
  let E : Finset X := {u,v,w}
  have included : E ⊆ T \ cover := by
    simp only [E,insert_subset_iff,singleton_subset_iff]
    exact ⟨hu,hv,hw⟩
  have clean (J) (hj : J ∈ M) : Disjoint E J := by
    apply disjoint_left.mpr
    intro x hx xj
    exact (mem_sdiff.mp (included hx)).2 (mem_biUnion.mpr ⟨J,hj,xj⟩)
  have fresh : E ∉ M := fun hm => disjoint_left.mp (clean E hm) (mem_insert_self ..) (mem_insert_self ..)
  have add : insert E M ∈ pool := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_powerset.mpr
      (included.trans sdiff_subset)) (mem_powerset.mp sub)),?_,?_⟩
    · intro J hJ
      rcases mem_insert.mp hJ with rfl|hJ
      · exact ⟨u,(mem_sdiff.mp hu).1,v,(mem_sdiff.mp hv).1,w,(mem_sdiff.mp hw).1,rfl,h⟩
      · exact fe J hJ
    · intro i hi j hj neq
      rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hj with rfl|hj
      · exact (neq rfl).elim
      · exact clean j hj
      · exact (clean i hi).symm
      · exact pair i hi j hj neq
  have no := maximal _ add
  rw [card_insert_of_notMem fresh] at no
  omega
