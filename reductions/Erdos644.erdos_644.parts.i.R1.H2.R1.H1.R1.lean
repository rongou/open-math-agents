import OMAReductions.R_Erdos644_erdos_644_parts_i_R1_H2_R1

-- Reduction Erdos644.erdos_644.parts.i.R1.H2.R1.H1.R1 of step Erdos644.erdos_644.parts.i.R1.H2.R1.H1
-- Credit: @EN1AK

/-! The hard-neighbourhood case splits according to whether the family contains two disjoint
edges.  Both branches retain the same uniformity, local seven-edge and hard-neighbourhood
hypotheses; only the disjointness alternative is added. -/

namespace OMA.R_Erdos644_erdos_644_parts_i_R1_H2_R1_H1_R1

/-- The hard-neighbourhood bound for pairwise intersecting families. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k ≥ K, ∀ (V : Type) [DecidableEq V]
    (G : Finset (Finset V)), (∀ e ∈ G, e.card = k) →
    (∀ E : Finset (Finset V), E ⊆ G → E.card ≤ 7 →
      (E : Set (Finset V)).HasFiniteTransversal 2) →
    (∃ a ∈ G, ¬ ({e : Finset V | e ∈ G ∧ k/4 < (a ∩ e).card} :
      Set (Finset V)).HasFiniteTransversal (k/(3*m))) →
    (∀ a ∈ G, ∀ b ∈ G, ¬ Disjoint a b) →
    (G : Set (Finset V)).HasFiniteTransversal ((3*m+4)*k/(4*m))

/-- The hard-neighbourhood bound for families containing two disjoint edges. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k ≥ K, ∀ (V : Type) [DecidableEq V]
    (G : Finset (Finset V)), (∀ e ∈ G, e.card = k) →
    (∀ E : Finset (Finset V), E ⊆ G → E.card ≤ 7 →
      (E : Set (Finset V)).HasFiniteTransversal 2) →
    (∃ a ∈ G, ¬ ({e : Finset V | e ∈ G ∧ k/4 < (a ∩ e).card} :
      Set (Finset V)).HasFiniteTransversal (k/(3*m))) →
    (∃ a ∈ G, ∃ b ∈ G, Disjoint a b) →
    (G : Set (Finset V)).HasFiniteTransversal ((3*m+4)*k/(4*m))

theorem main : H1 → H2 → OMA.R_Erdos644_erdos_644_parts_i_R1_H2_R1.H1 := by
  classical
  intro intersecting disjoint
  intro m hm
  obtain ⟨K₁, hK₁⟩ := intersecting m hm
  obtain ⟨K₂, hK₂⟩ := disjoint m hm
  refine ⟨max K₁ K₂, ?_⟩
  intro k hk V _ G uniform seven hard
  by_cases h : ∃ a ∈ G, ∃ b ∈ G, Disjoint a b
  · exact hK₂ k (le_trans (le_max_right _ _) hk) V G uniform seven hard h
  · apply hK₁ k (le_trans (le_max_left _ _) hk) V G uniform seven hard
    push_neg at h
    exact h

end OMA.R_Erdos644_erdos_644_parts_i_R1_H2_R1_H1_R1
