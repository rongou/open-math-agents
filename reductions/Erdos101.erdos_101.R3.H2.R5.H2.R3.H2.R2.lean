import OMAReductions.R_Erdos101_erdos_101_R3_H2_R5_H2_R3

namespace OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R3_H2_R2

open EuclideanGeometry
open scoped Classical

/-- Peel vertices of small positive degree, charging each deleted edge
to the first vertex that deletes it. -/
def H1 : Prop :=
  ∀ (U : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (p : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²) (d : ℝ),
    (∀ L ∈ A, ∀ i, p L i ∈ U) →
    0 ≤ d → d * U.card < A.card →
    ∃ B ⊆ A, B.Nonempty ∧ ∀ L ∈ B, ∀ i,
      d < ((B.filter (fun M => ∃ j, p M j = p L i)).card : ℝ)

/-- In any nonempty arrangement of matched secants, some marked point
lies on few of the four-point lines, relative to the ambient point count. -/
def H2 : Prop :=
  ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ U : Finset ℝ², N ≤ U.card →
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
    ∃ L ∈ B, ∃ i, ((B.filter (fun M => p L i ∈ M)).card : ℝ) ≤ ε * U.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R3.H2 := by
  classical
  intro peel sparse K ε hε
  obtain ⟨N, hN⟩ := sparse K (ε / 2) (by positivity)
  refine ⟨max N 1, ?_⟩
  intro U hU P hPP hUP hnc hsize X hX E hE hm A hA
  have hu : 0 < U.card := by omega
  by_contra! hdense
  have hw (L) (hL : L ∈ A) := (hA L hL).2
  let p := fun L => if hL : L ∈ A then (hw L hL).choose else fun _ => (0 : ℝ²)
  have hp (L) (hL : L ∈ A) :
      Function.Injective (p L) ∧ ∀ i, p L i ∈ X i ∧ p L i ∈ L := by
    simpa [p, hL] using (hw L hL).choose_spec
  have hlt : (ε / 2 * U.card) * U.card < (A.card : ℝ) := by
    apply lt_of_lt_of_le _ hdense
    have hpos : 0 < ε * (U.card : ℝ)^2 := by positivity
    nlinarith
  obtain ⟨B, hBA, hB, hdeg⟩ := peel U A p (ε / 2 * U.card)
    (fun L hL i => hX i ((hp L hL).2 i).1) (by positivity) hlt
  obtain ⟨L, hL, i, hsmall⟩ := hN U (by omega) P hPP hUP hnc hsize X hX E hE hm B hB p
    (fun M hM => ⟨(hA M (hBA hM)).1, hp M (hBA hM)⟩)
  have hsub : B.filter (fun M => ∃ j, p M j = p L i) ⊆ B.filter (fun M => p L i ∈ M) := by
    intro M hM
    obtain ⟨hMB, j, hj⟩ := Finset.mem_filter.mp hM
    exact Finset.mem_filter.mpr ⟨hMB, hj ▸ ((hp M (hBA hMB)).2 j).2⟩
  exact (not_lt_of_ge ((show
    ((B.filter (fun M => ∃ j, p M j = p L i)).card : ℝ) ≤
    ((B.filter (fun M => p L i ∈ M)).card : ℝ) by
      exact_mod_cast Finset.card_le_card hsub).trans hsmall)) (hdeg L hL i)

end OMA.R_Erdos101_erdos_101_R3_H2_R5_H2_R3_H2_R2
