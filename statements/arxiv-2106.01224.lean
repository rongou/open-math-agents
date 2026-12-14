import Mathlib

namespace OMA.S_arxiv_2106_01224

/-- Source: https://arxiv.org/abs/2106.01224, Lemmas 3, 10, and 11.
These are identities for partitions and unordered products in the paper's set language. -/

def Blocks {α : Type*} (S : Set (Set α)) : Prop :=
  (∀ s ∈ S, s.Nonempty) ∧
    ∀ s ∈ S, ∀ t ∈ S, s ≠ t → Disjoint s t

/-- Unordered Cartesian product; equal entries give a singleton. -/
def UnorderedProduct {α : Type*} (s t : Set α) : Set (Set α) :=
  {u | ∃ a ∈ s, ∃ b ∈ t, u = {a, b}}

/-- The intersecting powerset restricted to sets of size one or two. -/
def IntersectingPairs {α : Type*} (S : Set (Set α)) : Set (Set α) :=
  {u | u ⊆ ⋃₀ S ∧ (∀ s ∈ S, (u ∩ s).Nonempty) ∧ ∃ a b : α, u = {a, b}}

/-- The union of the unordered products of all pairs of constituent sets. -/
def ProductUnion {α : Type*} (S T : Set (Set α)) : Set (Set α) :=
  ⋃₀ {u | ∃ s ∈ S, ∃ t ∈ T, u = UnorderedProduct s t}

theorem main : ∀ (α : Type*),
    (∀ (S A B C : Set (Set α)), Blocks S → A ⊆ S → B ⊆ S → C ⊆ S →
      ((⋃₀ A = (⋃₀ B) ∪ (⋃₀ C)) ↔ A = B ∪ C) ∧
      ((⋃₀ A = (⋃₀ B) \ (⋃₀ C)) ↔ A = B \ C) ∧
      (⋃₀ A ≠ ⋃₀ B ↔ A ≠ B)) ∧
    (∀ s t : Set α, IntersectingPairs {s, t} = UnorderedProduct s t) ∧
    (∀ S T : Set (Set α), UnorderedProduct (⋃₀ S) (⋃₀ T) = ProductUnion S T) := by
  sorry

end OMA.S_arxiv_2106_01224
