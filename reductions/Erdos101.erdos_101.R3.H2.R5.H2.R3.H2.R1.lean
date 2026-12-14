import OMAReductions.R_Erdos101_erdos_101_R3_H2_R5_H2_R3

namespace OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R3_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Prune low-degree vertices in four labelled copies of U. Each deletion costs
fewer than d times the size of U edges, and there are at most four times the
size of U vertices available for deletion. -/
def H1 : Prop :=
  ∀ (U : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (p : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²) (d : ℝ), 0 < d →
    (∀ L ∈ A, ∀ i, p L i ∈ U) →
    4 * d * (U.card : ℝ)^2 < A.card →
    ∃ B ⊆ A, B.Nonempty ∧ ∀ L ∈ B, ∀ i,
      d * U.card ≤ ((B.filter (fun M => p M i = p L i)).card : ℝ)

/-- Every nonempty family of witnessed transversals has a vertex of low
degree in at least one of the four labelled point classes. -/
def H2 : Prop :=
  ∀ K : ℕ, ∀ d : ℝ, 0 < d → ∃ N : ℕ, ∀ U : Finset ℝ², N ≤ U.card →
    ∀ P : Fin 4 → Finset ℝ²,
    (∀ i j, i ≠ j → Disjoint (P i) (P j)) →
    (∀ i, Disjoint U (P i)) →
    NonCollinearFor 5 ((U ∪ Finset.univ.biUnion P : Finset ℝ²) : Set ℝ²) →
    (∑ i : Fin 4, (P i).card) ^ 2 ≤ K * U.card →
    ∀ X : Fin 4 → Finset ℝ², (∀ i, X i ⊆ U) →
    ∀ E : Fin 4 → ℝ² → Finset (AffineSubspace ℝ ℝ²),
    (∀ i, ∀ x ∈ X i, (E i x).card = 2 ∧ ∀ L ∈ E i x,
      x ∈ L ∧ ∃ a ∈ P i, ∃ b ∈ P i, a ≠ b ∧ line[ℝ, a, b] = L) →
    (∀ i, ∀ x ∈ X i, ∀ y ∈ X i, x ≠ y → Disjoint (E i x) (E i y)) →
    ∀ B : Finset (AffineSubspace ℝ ℝ²), B.Nonempty →
    ∀ p : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²,
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
      Function.Injective (p L) ∧ ∀ i, p L i ∈ X i ∧ p L i ∈ L) →
    ∃ L ∈ B, ∃ i, ((B.filter (fun M => p M i = p L i)).card : ℝ) < d * U.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R3.H2 := by
  classical
  intro prune low K ε hε
  obtain ⟨N, hN⟩ := low K (ε / 8) (by positivity)
  refine ⟨max N 1, ?_⟩
  intro U hU P hPP hUP hnc hsize X hX E hE hmatch A hA
  by_contra! hdense
  have hn : 0 < U.card := by omega
  have hpos : 0 < ε * (U.card : ℝ)^2 := by positivity
  have hstrict : 4 * (ε / 8) * (U.card : ℝ)^2 < A.card := by
    nlinarith only [hpos, hdense]
  choose q hq using fun L : ↥A => (hA L L.property).2
  let p := fun L => if h : L ∈ A then q ⟨L, h⟩ else fun _ => (0 : ℝ²)
  have hw (L) (h : L ∈ A) : Function.Injective (p L) ∧
      ∀ i, p L i ∈ X i ∧ p L i ∈ L := by
    simpa only [p, dif_pos h] using hq ⟨L, h⟩
  obtain ⟨B, hBA, hB, hdeg⟩ := prune U A p (ε / 8) (by positivity)
    (fun L h i => hX i ((hw L h).2 i).1) hstrict
  obtain ⟨L, hL, i, hlt⟩ := hN U (by omega) P hPP hUP hnc hsize X hX E hE hmatch B hB p
    (fun L h => ⟨(hA L (hBA h)).1, hw L (hBA h)⟩)
  exact (not_lt_of_ge (hdeg L hL i)) hlt

end OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R3_H2_R1
