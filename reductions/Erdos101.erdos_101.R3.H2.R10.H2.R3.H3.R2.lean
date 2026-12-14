import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R3

namespace OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R3_H3_R2

open EuclideanGeometry
open scoped Classical Finset

/- Peel vertices of small positive degree. Each deletion can charge its
removed edges to a different vertex. -/
def H1 : Prop :=
  ∀ (T : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²)) (k : ℕ),
    0 < T.card → T.card ^ 2 ≤ k * F.card →
    ∃ G ⊆ F, G.Nonempty ∧ ∀ p ∈ T,
      0 < (G.filter (fun L => p ∈ L)).card →
      T.card ≤ k * (G.filter (fun L => p ∈ L)).card

/- Geometric degeneracy for anchored transversals. In each nonempty
family some occupied point supports a small pencil. -/
def H2 : Prop :=
  ∀ k C : ℕ, 0 < k → ∃ N : ℕ, ∀ (T : Finset ℝ²) (W : Fin 4 → Finset ℝ²)
    (F : Finset (AffineSubspace ℝ ℝ²)), N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (∀ i, W i ⊆ T ∧ (W i).card ^ 2 ≤ C * T.card) →
    (∀ i j, i ≠ j → Disjoint (W i) (W j)) →
    (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      ∃ q : Fin 4 → ℝ², Function.Injective q ∧ ∀ i, q i ∈ T ∧ q i ∈ L ∧
        (∀ j, q i ∉ W j) ∧
        ∃ a ∈ W i, ∃ b ∈ W i, ∃ c ∈ W i, ∃ d ∈ W i,
          a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
          q i ∈ line[ℝ, a, b] ∧ q i ∈ line[ℝ, c, d]) →
    F.Nonempty → ∃ p ∈ T, 0 < (F.filter (fun L => p ∈ L)).card ∧
      k * (F.filter (fun L => p ∈ L)).card < T.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R3.H3 := by
  intro prune pencil k C hk
  obtain ⟨N, hN⟩ := pencil k C hk
  refine ⟨max N 1, ?_⟩
  intro T W F hlarge hnc hW hd hF
  by_contra! hdense
  obtain ⟨G, hGF, hne, hdegree⟩ := prune T F k (by omega) hdense
  obtain ⟨p, hp, hpos, hsmall⟩ := hN T W G ((le_max_left ..).trans hlarge)
    hnc hW hd (fun L hL => hF L (hGF hL)) hne
  exact (Nat.not_lt_of_ge (hdegree p hp hpos)) hsmall

end OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R3_H3_R2
