import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R3

namespace OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R3_H3_R1

open EuclideanGeometry
open scoped Classical Finset

/- Orient each line by two marked points. A dense family gives a dense
bipartite graph, since a pair determines its line. Two applications of
common-neighbor counting give many ordered copies of a four-cycle.
Opposite vertices are distinct in each copy. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ d N : ℕ, 0 < d ∧
    ∀ (T : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²))
      (q : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²),
      N ≤ T.card → T.card ^ 2 ≤ k * F.card →
      (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        Function.Injective (q L) ∧ ∀ i, q L i ∈ T ∧ q L i ∈ L) →
      ∃ R : Finset ((Fin 2 → ℝ²) × (Fin 2 → ℝ²)),
        T.card ^ 4 ≤ d * R.card ∧ ∀ r ∈ R,
          Function.Injective r.1 ∧ Function.Injective r.2 ∧
          ∀ i j, ∃ L ∈ F, q L 0 = r.1 i ∧ q L 1 = r.2 j

/- Count ordered quadrilaterals whose four cross-sides extend to the
prescribed four-color secant configuration. The normalization counts
quadruples of vertices, with no multiplicity from the anchor choices. -/
def H2 : Prop :=
  ∀ d C : ℕ, 0 < d → ∃ N : ℕ, ∀ (T : Finset ℝ²) (W : Fin 4 → Finset ℝ²)
    (R : Finset ((Fin 2 → ℝ²) × (Fin 2 → ℝ²))),
    N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (∀ i, W i ⊆ T ∧ (W i).card ^ 2 ≤ C * T.card) →
    (∀ i j, i ≠ j → Disjoint (W i) (W j)) →
    (∀ r ∈ R, Function.Injective r.1 ∧ Function.Injective r.2 ∧
      ∀ i j, ∃ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        ∃ q : Fin 4 → ℝ², q 0 = r.1 i ∧ q 1 = r.2 j ∧ Function.Injective q ∧
          ∀ t, q t ∈ T ∧ q t ∈ L ∧ (∀ s, q t ∉ W s) ∧
            ∃ a ∈ W t, ∃ b ∈ W t, ∃ c ∈ W t, ∃ e ∈ W t,
              a ≠ b ∧ c ≠ e ∧ line[ℝ, a, b] ≠ line[ℝ, c, e] ∧
              q t ∈ line[ℝ, a, b] ∧ q t ∈ line[ℝ, c, e]) →
    d * R.card < T.card ^ 4

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R3.H3 := by
  classical
  intro h1 h2 k C hk
  obtain ⟨d, M, hd, hM⟩ := h1 k hk
  obtain ⟨N, hN⟩ := h2 d C hd
  refine ⟨max M N, ?_⟩
  intro T W F hn hnc hW hdis hF
  by_contra! hdense
  have hex (L : AffineSubspace ℝ ℝ²) (hL : L ∈ F) := (hF L hL).2
  let q := fun L => if hL : L ∈ F then (hex L hL).choose else fun _ => (0 : ℝ²)
  have hq (L) (hL : L ∈ F) : Function.Injective (q L) ∧
      ∀ i, q L i ∈ T ∧ q L i ∈ L ∧ (∀ j, q L i ∉ W j) ∧
        ∃ a ∈ W i, ∃ b ∈ W i, ∃ c ∈ W i, ∃ e ∈ W i,
          a ≠ b ∧ c ≠ e ∧ line[ℝ, a, b] ≠ line[ℝ, c, e] ∧
          q L i ∈ line[ℝ, a, b] ∧ q L i ∈ line[ℝ, c, e] := by
    simpa only [q, dif_pos hL] using (hex L hL).choose_spec
  obtain ⟨R, hlarge, hR⟩ := hM T F q ((le_max_left ..).trans hn) hdense
    (fun L hL => ⟨(hF L hL).1, (hq L hL).1, fun i =>
      ⟨((hq L hL).2 i).1, ((hq L hL).2 i).2.1⟩⟩)
  apply (Nat.not_lt_of_ge hlarge)
  apply hN T W R ((le_max_right ..).trans hn) hnc hW hdis
  intro r hr
  obtain ⟨hx, hy, hs⟩ := hR r hr
  refine ⟨hx, hy, fun i j => ?_⟩
  obtain ⟨L, hL, h0, h1'⟩ := hs i j
  exact ⟨L, (hF L hL).1, q L, h0, h1', hq L hL⟩

end OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R3_H3_R1
