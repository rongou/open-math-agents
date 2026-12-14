import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3_H2_R3

namespace OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R3_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Two applications of the common-neighbor count give many labeled copies
of the complete bipartite graph on two vertices in each class. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ (m : ℕ), N ≤ m → ∀ (α : Type) (A D : Finset α) (E : Finset (α × α)),
    A.card ≤ m → D.card ≤ m → E ⊆ A ×ˢ D → δ * (m : ℝ) ^ 2 ≤ E.card →
    ∃ R : Finset ((α × α) × (α × α)), η * (m : ℝ) ^ 4 ≤ R.card ∧
      ∀ r ∈ R, r.1.1 ≠ r.1.2 ∧ r.2.1 ≠ r.2.2 ∧
        (r.1.1, r.2.1) ∈ E ∧ (r.1.1, r.2.2) ∈ E ∧
        (r.1.2, r.2.1) ∈ E ∧ (r.1.2, r.2.2) ∈ E

/-- Geometric core: doubly blocked quadrilaterals have vanishing density
among ordered endpoint quadruples when the blocker budget is linear. -/
def H2 : Prop :=
  ∀ η K : ℝ, 0 < η → 0 < K → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    ∀ (A D B : Finset ℝ²) (s t u : ℝ) (R : Finset ((ℝ² × ℝ²) × (ℝ² × ℝ²))),
      A.card ≤ m → D.card ≤ m → (B.card : ℝ) ≤ K * m →
      NonCollinearFor 5 ((A ∪ D ∪ B : Finset ℝ²) : Set ℝ²) →
      (∀ a ∈ A, a 0 < s) → (∀ d ∈ D, u < d 0) →
      (∀ r ∈ R, r.1.1 ≠ r.1.2 ∧ r.2.1 ≠ r.2.2 ∧
        ∀ a ∈ ({r.1.1, r.1.2} : Finset ℝ²), ∀ d ∈ ({r.2.1, r.2.2} : Finset ℝ²),
          a ∈ A ∧ d ∈ D ∧ ∃ b ∈ B, ∃ c ∈ B,
          s < b 0 ∧ b 0 < t ∧ t < c 0 ∧ c 0 < u ∧
          b ∈ line[ℝ, a, d] ∧ c ∈ line[ℝ, a, d]) →
      (R.card : ℝ) < η * (m : ℝ) ^ 4

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R3.H2 := by
  intro count geometry δ K hδ hK
  obtain ⟨η, hη, N, many⟩ := count δ hδ
  obtain ⟨L, few⟩ := geometry η K hη hK
  refine ⟨max N L, ?_⟩
  intro m hm A D B E s t u hA hD sub dense nc left right hit
  by_contra! small
  obtain ⟨R, lower, rectangles⟩ := many m ((le_max_left ..).trans hm)
    ℝ² A D E hA hD sub dense
  apply (not_lt_of_ge lower)
  apply few m ((le_max_right ..).trans hm) A D B s t u R hA hD small nc left right
  intro r hr
  obtain ⟨ha, hd, e₁, e₂, e₃, e₄⟩ := rectangles r hr
  refine ⟨ha, hd, ?_⟩
  intro a ha d hd
  have edge : (a, d) ∈ E := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hd
    rcases ha with rfl | rfl <;> rcases hd with rfl | rfl <;> assumption
  exact ⟨(Finset.mem_product.mp (sub edge)).1, (Finset.mem_product.mp (sub edge)).2,
    hit _ edge⟩

end OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R3_H2_R1
