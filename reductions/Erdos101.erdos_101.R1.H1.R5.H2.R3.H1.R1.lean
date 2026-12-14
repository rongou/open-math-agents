import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5_H2_R3

namespace OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H1_R1

open EuclideanGeometry
open scoped Classical

/-- Count the four-point traces of the incident lines. A trace can be
counted at most four times, and distinct traces share at most one point. -/
def H1 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∀ S T : Finset ℝ², T ⊆ S →
    NonCollinearFor 5 (S : Set ℝ²) → τ * S.card ≤ T.card →
    (∀ p ∈ T, ∃ Ls : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ Ls.card ∧
      ∀ L ∈ Ls, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ E : Finset (Finset ℝ²), (τ ^ 2 / 4) * S.card ^ 2 ≤ E.card ∧
      (∀ e ∈ E, e ⊆ S ∧ e.card = 4 ∧ (e ∩ T).Nonempty) ∧
      (∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1) ∧
      ∀ e ∈ E, Collinear ℝ (e : Set ℝ²)

/-- Ordered extraction for a linear four-uniform hypergraph with a marked
vertex set. Charge edges repeating a block to within-block pairs, then
average the surviving edges over ordered choices of four blocks. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ S T : Finset ℝ², ∀ E : Finset (Finset ℝ²), N ≤ S.card → T ⊆ S →
    (∀ p ∈ S, ∀ q ∈ S, p 0 = q 0 → p = q) →
    ρ * S.card ^ 2 ≤ E.card →
    (∀ e ∈ E, e ⊆ S ∧ e.card = 4 ∧ (e ∩ T).Nonempty) →
    (∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1) →
    ∃ A B C D : Finset ℝ², A ⊆ T ∧ B ⊆ S ∧ C ⊆ S ∧ D ⊆ S ∧
      [A, B, C, D].Nodup ∧
      (∀ U ∈ [A, B, C, D], ∀ V ∈ [A, B, C, D], U ≠ V →
        (∀ u ∈ U, ∀ v ∈ V, u 0 < v 0) ∨ (∀ u ∈ U, ∀ v ∈ V, v 0 < u 0)) ∧
      δ * S.card ^ 2 ≤ ((A ×ˢ B).filter (fun ab => ∃ u ∈ C, ∃ v ∈ D,
        {ab.1, ab.2, u, v} ∈ E)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3.H1 := by
  classical
  intro traces extract τ hτ
  obtain ⟨δ, hδ, N, hN⟩ := extract (τ ^ 2 / 4) (by positivity)
  refine ⟨δ, hδ, N, ?_⟩
  intro S T hn ht hx hnc hsize hstars
  obtain ⟨E, hdense, hedges, hlinear, hcol⟩ := traces τ hτ S T ht hnc hsize hstars
  obtain ⟨A, B, C, D, ha, hb, hc, hd, hnd, hsep, hcount⟩ :=
    hN S T E hn ht hx hdense hedges hlinear
  refine ⟨A, B, C, D, ha, hb, hc, hd, hnd, hsep, hcount.trans ?_⟩
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro ab hab
  obtain ⟨hpair, u, hu, v, hv, he⟩ := Finset.mem_filter.mp hab
  refine Finset.mem_filter.mpr ⟨hpair, u, hu, v, hv, ?_⟩
  simpa using hcol _ he

end OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R3_H1_R1
