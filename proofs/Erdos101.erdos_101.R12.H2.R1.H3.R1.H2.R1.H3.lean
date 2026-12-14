import OMAReductions.R_Erdos101_erdos_101_R12_H2_R1_H3_R1_H2_R1
import Mathlib

open Finset
open scoped Classical

/- Delete a vertex of degree below t together with all incident edges.
The strict surplus of the edge count over t times the vertex count
remains positive, so the recursion cannot return an empty edge set. -/
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R1_H2_R1.H3 := by
  intro α β _ L W B t ht h positive
  induction L using Finset.strongInductionOn generalizing W with
  | _ L ih =>
    by_cases good : ∀ a ∈ L, t ≤ ((W.filter fun p => a ∈ B p).card : ℝ)
    · have hw : (0:ℝ) < W.card := (mul_nonneg ht (Nat.cast_nonneg _)).trans_lt h
      exact ⟨L,W,Subset.rfl,Subset.rfl,card_pos.mp (by exact_mod_cast hw),positive,good⟩
    push Not at good
    obtain ⟨a,ha,small⟩ := good
    let V := W.filter fun p => a ∉ B p
    have update : t*((L.erase a).card:ℝ) < V.card := by
      have e : ((W.filter fun p => a ∈ B p).card:ℝ) + V.card = W.card := by
        exact_mod_cast card_filter_add_card_filter_not (s:=W) (fun p => a ∈ B p)
      have k : ((L.erase a).card:ℝ)+1=L.card := by exact_mod_cast card_erase_add_one ha
      rw [← k] at h
      linarith
    have stay (p : β) (hp : p ∈ V) : B p ⊆ L.erase a := by
      obtain ⟨pw,pa⟩ := mem_filter.mp hp
      intro b hb
      exact mem_erase.mpr ⟨fun e => pa (e ▸ hb),positive p pw hb⟩
    obtain ⟨U,F,hu,hf,other⟩ := ih (L.erase a) (erase_ssubset ha) V update stay
    exact ⟨U,F,hu.trans (erase_subset ..),hf.trans (filter_subset ..),other⟩
