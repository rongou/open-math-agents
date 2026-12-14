import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R3

namespace OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R3_H1_R1

open EuclideanGeometry Finset
open scoped Classical

/-- Peeling points of low degree from a dense family leaves a nonempty
subconfiguration in which every point lies on many surviving lines. -/
def H1 : Prop :=
  ∀ (s n : ℕ) (U : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    0 < n → U.card ≤ n → (∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
    n ^ 2 ≤ 4 * s * A.card →
    ∃ V ⊆ U, V.Nonempty ∧ ∃ E ⊆ A,
      (∀ L ∈ E, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) ∧
      ∀ p ∈ V, n ≤ 4 * s * (E.filter (fun L => p ∈ L)).card

/-- After deleting anchors, every nonempty supported subconfiguration
has a point of low degree among its anchor-avoiding four-point lines. -/
def H2 : Prop :=
  let supported (G : Finset ℝ²) (p : ℝ²) : Prop :=
    p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]
  ∀ s C : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∃ F : Finset ℝ², F ⊆ B ∧ F.card ≤ 12 ∧
      ¬ AlgebraicIndependent ℚ (fun z : {a : ℝ² // a ∈ F} × Fin 2 => z.1.val.ofLp z.2)) →
    (∀ p ∈ T, supported B p) →
    (∃ M : Finset (Finset ℝ² × AffineSubspace ℝ ℝ²), B.card < 256*s*(C+1)*M.card ∧
      (M : Set (Finset ℝ² × AffineSubspace ℝ ℝ²)).PairwiseDisjoint Prod.fst ∧ Set.InjOn Prod.snd (M : Set (Finset ℝ² × AffineSubspace ℝ ℝ²)) ∧
      ∀ e ∈ M, e.1 ⊆ B ∧ e.1.Nonempty ∧ e.1.card ≤ 16 ∧
        ∃ P ⊆ T, P.card = 4 ∧ (∀ p ∈ P, supported e.1 p) ∧
          e.2 ∈ linesWithPointsFor 4 (P : Set ℝ²) ∧
            ∀ a ∈ B, ∀ b ∈ B, a ≠ b → e.2 ≠ line[ℝ,a,b]) →
    ∃ D ⊆ B, 16 * s * (C + 1) * D.card ≤ B.card ∧
      ∀ V : Finset ℝ², V.Nonempty → V ⊆ T → (∀ p ∈ V, supported (B \ D) p) →
        ∀ E : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ E, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ ∀ a ∈ B, a ∉ L) →
          ∃ p ∈ V, 4 * s * (E.filter (fun L => p ∈ L)).card < T.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R3.H1 := by
  classical
  intro peel low s C hs
  obtain ⟨N, hN⟩ := low s C hs
  refine ⟨max N 1, ?_⟩
  intro T B size cap sub budget dep gen cert
  obtain ⟨D, hD, cost, hlow⟩ := hN T B ((le_max_left _ _).trans size)
    cap sub budget dep gen cert
  refine ⟨D, hD, cost, ?_⟩
  intro U _ hUT supported A hA
  by_contra! dense
  obtain ⟨V, hVU, ne, E, hEA, rich, degree⟩ := peel s T.card U A
    ((le_max_right N 1).trans size) (card_le_card hUT) (fun L h => (hA L h).1) dense
  obtain ⟨p, hp, small⟩ := hlow V ne (hVU.trans hUT)
    (fun p h => supported p (hVU h)) E
    (fun L h => ⟨rich L h, (hA L (hEA h)).2⟩)
  exact small.not_ge (degree p hp)

end OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R3_H1_R1
