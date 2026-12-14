import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H1_R2

namespace OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H1_R2_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/- Order U by slope, breaking ties arbitrarily, and split the order into
consecutive blocks of size at most h. At most h |U| pairs lie within one
block. Each such pair spoils at most one crossing, costing at most four
incidences. Choose h a small fixed fraction of |U| and pigeonhole the
surviving incidences by the four blocks and the block of the popular line.
Slopes tied across a block boundary can be handled by a generic shear of
the ordering coordinate, or by keeping weak separation at the boundary. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ (U Q T : Finset ℝ²), N ≤ U.card → T ⊆ U → ε * U.card ≤ T.card →
    (∀ q ∈ Q, (U.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) →
    (∀ a ∈ T, ε * U.card ≤ (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card) →
    ∃ (B : Fin 4 → Finset ℝ²) (k : Fin 4) (S : Finset ℝ²),
      (∀ i, B i ⊆ U) ∧ (∀ i j, i < j → Disjoint (B i) (B j)) ∧
      (∀ i j, i < j → ∀ a ∈ B i, ∀ b ∈ B j, a 0 ≤ b 0) ∧
      S ⊆ T ∧ S ⊆ B k ∧ η * U.card ≤ S.card ∧
      ∀ a ∈ S, η * U.card ≤ (Q.filter (fun q =>
        q 1 = a 0 * q 0 - a 1 ∧ ∀ i, ∃ b ∈ B i, q 1 = b 0 * q 0 - b 1)).card

/- Inverse problem for four slope-separated families. The distinguished
family consists in part of lines carrying many simultaneous intersections
with all three other families. The ambient size M allows unused lines. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (M : ℕ) (B : Fin 4 → Finset ℝ²) (k : Fin 4) (S Q : Finset ℝ²),
    N ≤ M → (Finset.univ.biUnion B).card ≤ M →
    (∀ i j, i < j → Disjoint (B i) (B j)) →
    (∀ i j, i < j → ∀ a ∈ B i, ∀ b ∈ B j, a 0 ≤ b 0) →
    (∀ q : ℝ², ((Finset.univ.biUnion B).filter
      (fun a => q 1 = a 0 * q 0 - a 1)).card ≤ 4) →
    S ⊆ B k → η * M ≤ S.card →
    (∀ a ∈ S, η * M ≤ (Q.filter (fun q =>
      q 1 = a 0 * q 0 - a 1 ∧ ∀ i, ∃ b ∈ B i, q 1 = b 0 * q 0 - b 1)).card) →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      c * M ≤ (S.filter (fun a => eval (fun i => a i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H1_R2.H2 := by
  intro extract inverse ε hε
  obtain ⟨η, hη, N, he⟩ := extract ε hε
  obtain ⟨d, c, hc, L, hi⟩ := inverse η hη
  refine ⟨d, c, hc, max N L, ?_⟩
  intro U Q T hsize hTU hT hcap hfour hpop
  obtain ⟨B, k, S, hB, hdj, hord, hST, hSk, hS, hp⟩ :=
    he U Q T ((le_max_left N L).trans hsize) hTU hT hfour hpop
  have hsub : Finset.univ.biUnion B ⊆ U := by
    intro a ha
    obtain ⟨i, _, hab⟩ := Finset.mem_biUnion.mp ha
    exact hB i hab
  obtain ⟨F, hF, hdeg, hcount⟩ := hi U.card B k S Q
    ((le_max_right N L).trans hsize) (Finset.card_le_card hsub) hdj hord
    (fun q => (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hcap q))
    hSk hS hp
  exact ⟨F, hF, hdeg, hcount.trans (Nat.cast_le.mpr
    (Finset.card_le_card (Finset.filter_subset_filter _ hST)))⟩

end OMA.R_Erdos101_erdos_101_R6_H2_R2_H1_R2_H1_R2_H2_R1
