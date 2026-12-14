import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R3

namespace OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R3_H2_R1

open EuclideanGeometry
open scoped Classical Finset

/-- Select one middle witness per good endpoint pair. The resulting triangles
in the three-part shadow graph are edge-disjoint since each secant has only
four points and visits all four blocks. Triangle removal then gives cubically
many triangles. Collinear triangles account for at most one per endpoint pair. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ d M : ℕ, ∀ T : Finset ℝ², M ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) →
    ∀ f : ℝ² →ₗ[ℝ] ℝ, ∀ U : Fin 4 → Finset ℝ², (∀ i, U i ⊆ T) →
    (∀ i j, i < j → ∀ p ∈ U i, ∀ q ∈ U j, f p < f q) →
    T.card ^ 2 ≤ k * (((U 0) ×ˢ (U 3)).filter (fun e =>
      (∃ p ∈ U 1, p ∈ line[ℝ,e.1,e.2]) ∧
      (∃ q ∈ U 2, q ∈ line[ℝ,e.1,e.2]))).card →
    let side := fun (a b : ℝ²) => ∀ i, ∃ p ∈ U i, p ∈ line[ℝ,a,b]
    let triangles := ((U 0) ×ˢ ((U 1) ×ˢ (U 3))).filter (fun t =>
      t.2.1 ∉ line[ℝ,t.1,t.2.2] ∧ side t.1 t.2.1 ∧
        side t.2.1 t.2.2 ∧ side t.1 t.2.2)
    T.card ^ 3 ≤ d * triangles.card

/-- In the three-part graph of secants meeting all four blocks of an anchor-generated
configuration, noncollinear triangles with vertices in the designated
blocks have vanishing density. Each such triangle uses three distinct lines. -/
def H2 : Prop :=
  ∀ d C : ℕ, ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ u ∈ B, ∃ v ∈ B,
      a ≠ b ∧ u ≠ v ∧ line[ℝ,a,b] ≠ line[ℝ,u,v] ∧
      p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,u,v]) →
    ∀ f : ℝ² →ₗ[ℝ] ℝ, ∀ U : Fin 4 → Finset ℝ², (∀ i, U i ⊆ T) →
    (∀ i j, i < j → ∀ p ∈ U i, ∀ q ∈ U j, f p < f q) →
    let side := fun (a b : ℝ²) => ∀ i, ∃ p ∈ U i, p ∈ line[ℝ,a,b]
    let triangles := ((U 0) ×ˢ ((U 1) ×ˢ (U 3))).filter (fun t =>
      t.2.1 ∉ line[ℝ,t.1,t.2.2] ∧ side t.1 t.2.1 ∧
        side t.2.1 t.2.2 ∧ side t.1 t.2.2)
    d * triangles.card < T.card ^ 3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R3.H2 := by
  intro extract sparse k C
  obtain ⟨d, M, many⟩ := extract k
  obtain ⟨N, few⟩ := sparse d C
  refine ⟨max M N, ?_⟩
  intro T B hsize hfive hsub hbudget hgen f U hU hord
  by_contra! dense
  exact (Nat.not_lt_of_ge
    (many T ((le_max_left M N).trans hsize) hfive f U hU hord dense))
    (few T B ((le_max_right M N).trans hsize) hfive hsub hbudget hgen f U hU hord)

end OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R3_H2_R1
