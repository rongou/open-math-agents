import OMAReductions.R_opg_negative_association_in_uniform_forests_R1_H2_R1
import Mathlib

/-!
# Forests blocked by a marked edge

Pair every forest containing f with the forest obtained by deleting f.
The unpaired forests avoid f and become cyclic when f is inserted.
Perform the same pairing with e required, then cancel the paired terms.
-/

namespace OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1

open SimpleGraph OMA.S_opg_negative_association_in_uniform_forests

/-- Deletion partitions the count into two copies of the extendible class
and one copy of the forests in which inserting f creates a cycle. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (f : Sym2 V)
    (S : Set (Sym2 V)), f ∈ G.edgeSet → f ∉ S →
    numForests G S = 2 * numForests G (insert f S) +
      {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧
        S ⊆ F ∧ f ∉ F ∧ ¬ (fromEdgeSet (insert f F)).IsAcyclic}.ncard

/-- The remaining comparison only involves forests where adding f
closes a cycle, paired with forests already containing f. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (e f : Sym2 V),
    e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f → ¬ G.IsBridge e → ¬ G.IsBridge f →
    (∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ e ∈ p.edges ∧ f ∈ p.edges) →
    numForests G {e, f} *
      {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧
        (∅ : Set (Sym2 V)) ⊆ F ∧ f ∉ F ∧ ¬ (fromEdgeSet (insert f F)).IsAcyclic}.ncard ≤
    numForests G {f} *
      {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧
        ({e} : Set (Sym2 V)) ⊆ F ∧ f ∉ F ∧ ¬ (fromEdgeSet (insert f F)).IsAcyclic}.ncard

theorem main : H1 → H2 → OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1.H1 := by
  intro splitCount blocked V _ G e f he hf hne be bf cycle
  have h0 := splitCount V G f ∅ hf (by simp)
  have hE := splitCount V G f {e} hf (by simpa using Ne.symm hne)
  rw [show (insert f ({e} : Set (Sym2 V))) = {e, f} from Set.pair_comm f e] at hE
  have key := blocked V G e f he hf hne be bf cycle
  have single : insert f (∅ : Set (Sym2 V)) = {f} := by
    ext x
    simp
  rw [single] at h0
  rw [h0, hE, mul_add, add_mul]
  apply Nat.add_le_add
  · exact le_of_eq (by ring)
  · simpa only [mul_comm] using key

end OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1_H1_R1
