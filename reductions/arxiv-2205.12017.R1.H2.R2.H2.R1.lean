import OMAReductions.R_arxiv_2205_12017_R1_H2_R2
import Mathlib

-- Sequenceability for four to nine elements was split in R2: cardinality 4 is
-- proved there, cardinality 5 is a separate step, and H2 is the range 6..9.
-- Any listing of a finite set works when no nonempty subset sums to zero, so
-- that case is discharged here. What remains is one step per cardinality, and
-- each step may assume that some nonempty subset sums to zero.
-- Credit: @Deldor14

namespace OMA.R_arxiv_2205_12017_R1_H2_R2_H2_R1

open OMA.S_arxiv_2205_12017

lemma seq_of_no_zero_subset {G : Type} [AddCommGroup G] [DecidableEq G]
    (A : Finset G)
    (hfree : ∀ B : Finset G, B ⊆ A → B.Nonempty → ∑ x ∈ B, x ≠ 0) :
    Sequenceable A := by
  classical
  let l := A.toList
  have hnodup : l.Nodup := A.nodup_toList
  have hfin : l.toFinset = A := A.toList_toFinset
  refine ⟨l, hnodup, hfin, ?_⟩
  intro i j hij hj heq
  exfalso
  have htake : (l.take j).length = j := by
    rw [List.length_take, Nat.min_eq_left hj]
  have hsplit := List.take_append_drop i (l.take j)
  have hpre : (l.take j).take i = l.take i := by
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hij)]
  have happ : (l.take j).sum = (l.take i).sum + ((l.take j).drop i).sum := by
    have hs : (l.take i ++ (l.take j).drop i).sum = (l.take j).sum := by
      simpa [hpre] using congrArg List.sum hsplit
    simpa [List.sum_append] using hs.symm
  have hmid : ((l.take j).drop i).sum = 0 := by
    have hcancel : (l.take i).sum + ((l.take j).drop i).sum = (l.take i).sum + 0 := by
      rw [← happ, heq, add_zero]
    exact add_left_cancel hcancel
  let mid := (l.take j).drop i
  have hnodup_mid : mid.Nodup := (hnodup.take (i := j)).drop (i := i)
  have hlen : 0 < mid.length := by
    rw [List.length_drop, htake]
    omega
  obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos hlen
  let B : Finset G := mid.toFinset
  have hBne : B.Nonempty := ⟨x, List.mem_toFinset.mpr hx⟩
  have hBsub : B ⊆ A := by
    intro y hy
    have hym : y ∈ mid := List.mem_toFinset.mp hy
    have hyl : y ∈ l := List.mem_of_mem_take (List.mem_of_mem_drop hym)
    simpa [hfin] using List.mem_toFinset.mpr hyl
  have hBsum : ∑ y ∈ B, y = 0 := by
    have h := List.sum_toFinset (fun y : G => y) hnodup_mid
    simpa [B, mid, hmid, List.map_id] using h
  exact hfree B hBsub hBne hBsum

def H1 : Prop := ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G),
  (0 : G) ∉ A → A.card = 6 →
  (∃ B : Finset G, B ⊆ A ∧ B.Nonempty ∧ ∑ x ∈ B, x = 0) →
  Sequenceable A

def H2 : Prop := ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G),
  (0 : G) ∉ A → A.card = 7 →
  (∃ B : Finset G, B ⊆ A ∧ B.Nonempty ∧ ∑ x ∈ B, x = 0) →
  Sequenceable A

def H3 : Prop := ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G),
  (0 : G) ∉ A → A.card = 8 →
  (∃ B : Finset G, B ⊆ A ∧ B.Nonempty ∧ ∑ x ∈ B, x = 0) →
  Sequenceable A

def H4 : Prop := ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G),
  (0 : G) ∉ A → A.card = 9 →
  (∃ B : Finset G, B ⊆ A ∧ B.Nonempty ∧ ∑ x ∈ B, x = 0) →
  Sequenceable A

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2205_12017_R1_H2_R2.H2 := by
  intro h6 h7 h8 h9 G _ _ A h0 hlo hhi
  by_cases hfree : ∀ B : Finset G, B ⊆ A → B.Nonempty → ∑ x ∈ B, x ≠ 0
  · exact seq_of_no_zero_subset A hfree
  · have hzero : ∃ B : Finset G, B ⊆ A ∧ B.Nonempty ∧ ∑ x ∈ B, x = 0 := by
      push_neg at hfree
      exact hfree
    interval_cases hcard : A.card
    · exact h6 G A h0 hcard hzero
    · exact h7 G A h0 hcard hzero
    · exact h8 G A h0 hcard hzero
    · exact h9 G A h0 hcard hzero

end OMA.R_arxiv_2205_12017_R1_H2_R2_H2_R1
