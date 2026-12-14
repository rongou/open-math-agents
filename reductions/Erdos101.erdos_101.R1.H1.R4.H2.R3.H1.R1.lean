import OMAReductions.R_Erdos101_erdos_101_R1_H1_R4_H2_R3

namespace OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R3_H1_R1

open EuclideanGeometry
open scoped Classical

/-- Color the vertices independently with four colors. Conditional on a marked
vertex having color zero, each incident four-point line supplies a neighbor
in color one and witnesses in colors two and three with probability 6/64.
Averaging retains many centers of large transversal degree. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ κ : ℝ, 0 < κ ∧ ∀ S W : Finset ℝ²,
    W ⊆ S → η * S.card ≤ W.card →
    (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ (f : ℝ² → Fin 4) (U : Finset ℝ²), U ⊆ W ∧ κ * S.card ≤ U.card ∧
      ∀ p ∈ U, f p = 0 ∧ κ * S.card ≤
        ((S.filter fun q => f q = 1 ∧
          (∃ r ∈ S, f r = 2 ∧ r ∈ line[ℝ, p, q]) ∧
          (∃ s ∈ S, f s = 3 ∧ s ∈ line[ℝ, p, q])).card : ℝ)

/-- Geometric inverse problem for a colored bipartite graph. Join a center
to a color-one vertex when the secant crosses both other color classes at
sample points. Seek a bounded monomial dependence on many centers. -/
def H2 : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (S U : Finset ℝ²) (f : ℝ² → Fin 4), N ≤ S.card → U ⊆ S →
    NonCollinearFor 5 (S : Set ℝ²) → κ * S.card ≤ U.card →
    (∀ p ∈ U, f p = 0 ∧ κ * S.card ≤
        ((S.filter fun q => f q = 1 ∧
          (∃ r ∈ S, f r = 2 ∧ r ∈ line[ℝ, p, q]) ∧
          (∃ s ∈ S, f s = 3 ∧ s ∈ line[ℝ, p, q])).card : ℝ)) →
    let I := Fin (d+1) × Fin (d+1)
    ∃ (B : Finset ℝ²) (a : I → ℝ), B ⊆ U ∧ c * S.card ≤ B.card ∧ a ≠ 0 ∧
      ∀ p ∈ B, ∑ j, (p 0 ^ (j.1 : ℕ) * p 1 ^ (j.2 : ℕ)) * a j = 0

/-- Every tuple drawn from a subset in the kernel of a nonzero linear
functional gives a singular matrix. Count these tuples via inclusion. -/
def H3 : Prop :=
  ∀ (I X : Type) [Fintype I] [DecidableEq I] (v : X → I → ℝ)
    (W B : Finset X), B ⊆ W → ∀ a : I → ℝ, a ≠ 0 →
    (∀ p ∈ B, ∑ j, v p j * a j = 0) →
    (B.card : ℝ) ^ Fintype.card I ≤
      ((Finset.univ.filter fun t : I → W =>
        Matrix.det (fun i j : I => v (t i) j) = 0).card : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R3.H1 := by
  intro hcolor hgeom hcount η hη
  obtain ⟨κ, hκ, hc⟩ := hcolor η hη
  obtain ⟨d, c, hpos, N, hg⟩ := hgeom κ hκ
  let I := Fin (d+1) × Fin (d+1)
  refine ⟨d, c ^ Fintype.card I, pow_pos hpos _, N, ?_⟩
  intro S W hN hWS hnc hW _ _ _ _ hstars
  obtain ⟨f, U, hUW, hU, hu⟩ := hc S W hWS hW hstars
  obtain ⟨B, a, hBU, hB, ha, hz⟩ := hg S U f hN (hUW.trans hWS) hnc hU hu
  let v (p : ℝ²) (j : I) := p 0 ^ (j.1 : ℕ) * p 1 ^ (j.2 : ℕ)
  have hw : (W.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hWS
  have hb := (mul_le_mul_of_nonneg_left hw hpos.le).trans hB
  change c ^ Fintype.card I * (W.card : ℝ) ^ Fintype.card I ≤ _
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hb _).trans
    (hcount I ℝ² v W B (hBU.trans hUW) a ha hz)

end OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R3_H1_R1
