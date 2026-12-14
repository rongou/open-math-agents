import OMAReductions.R_Erdos101_erdos_101_R5_H2_R4_H2_R1_H2_R2

namespace OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R1_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical

/-- A dense ternary relation contains a positive density of labelled boxes
with two distinct vertices in each of three disjoint parts. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ (P : Type) (V : Finset P) (T : Set (P × P × P)) (E : P → P → Prop),
      N ≤ V.card →
      (∀ z ∈ T, z.1 ∈ V ∧ z.2.1 ∈ V ∧ z.2.2 ∈ V ∧
        E z.1 z.2.1 ∧ E z.2.1 z.2.2 ∧ E z.2.2 z.1) →
      δ * (V.card : ℝ) ^ 3 ≤ T.ncard →
      η * (V.card : ℝ) ^ 6 ≤
        (({f : Fin 3 → Fin 2 → P | Function.Injective (Function.uncurry f) ∧
          (∀ i j, f i j ∈ V) ∧ ∀ i j k, E (f i j) (f (i + 1) k)} :
          Set (Fin 3 → Fin 2 → P)).ncard : ℝ)

/-- Geometric sparsity of injectively labelled octahedra. Each of the twelve
cross-pairs must have a selected supporting line. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (V : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ t a b d : ℝ, a < b → b < d →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        ∀ J ∈ [Set.Iio a, Set.Ioo a b, Set.Ioo b d, Set.Ioi d],
          ∃ p ∈ V, p ∈ L ∧ p 0 + t * p 1 ∈ J) →
      (({f : Fin 3 → Fin 2 → ℝ² | Function.Injective (Function.uncurry f) ∧
        (∀ i j, f i j ∈ V) ∧ ∀ i j k, ∃ L ∈ A, f i j ∈ L ∧ f (i + 1) k ∈ L} :
        Set (Fin 3 → Fin 2 → ℝ²)).ncard : ℝ) < η * (V.card : ℝ) ^ 6

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R1_H2_R2.H2 := by
  intro boxes sparse δ hδ
  obtain ⟨η, hη, n, many⟩ := boxes δ hδ
  obtain ⟨m, few⟩ := sparse η hη
  refine ⟨max n m, ?_⟩
  intro V A hn hfive t a b d hab hbd hA
  apply lt_of_not_ge
  intro dense
  apply (not_le_of_gt (few V A (le_trans (le_max_right ..) hn) hfive t a b d hab hbd hA))
  apply many ℝ² V _ (fun p q => ∃ L ∈ A, p ∈ L ∧ q ∈ L)
    (le_trans (le_max_left ..) hn) _ dense
  rintro z ⟨hp, hq, hr, L, hL, M, hM, K, hK, _, _, _, _, _, _, hpL, hqL, hqM, hrM, hrK, hpK⟩
  exact ⟨hp, hq, hr, ⟨L, hL, hpL, hqL⟩, ⟨M, hM, hqM, hrM⟩, ⟨K, hK, hrK, hpK⟩⟩

end OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R1_H2_R2_H2_R1
