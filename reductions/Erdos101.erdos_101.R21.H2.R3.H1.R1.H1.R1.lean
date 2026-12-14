import OMAReductions.R_Erdos101_erdos_101_R21_H2_R3_H1_R1

namespace OMA.R_Erdos101_erdos_101_R21_H2_R3_H1_R1_H1_R1

open EuclideanGeometry
open scoped Classical

-- Pruning vertices of small degree leaves a large induced configuration.
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (u d : ℝ), 0 < u → 0 < d →
    NonCollinearFor 5 (S : Set ℝ²) →
    d * S.card ≤ ((S.filter (fun a => u * (S.card : ℝ) ≤
      {L ∈ linesWithPointsFor 4 (S : Set ℝ²) | a ∈ L}.ncard)).card : ℝ) →
    ∃ T : Finset ℝ², T ⊆ S ∧ NonCollinearFor 5 (T : Set ℝ²) ∧
      u * d / 8 * S.card ≤ T.card ∧
      ∀ a ∈ T, u * d / 8 * T.card ≤
        {L ∈ linesWithPointsFor 4 (T : Set ℝ²) | a ∈ L}.ncard

-- Every large configuration has a point lying on few four-point lines.
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ M : ℕ, ∀ T : Finset ℝ², M ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) →
    ∃ a ∈ T, ({L ∈ linesWithPointsFor 4 (T : Set ℝ²) | a ∈ L}.ncard : ℝ)
      < c * T.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R21_H2_R3_H1_R1.H1 := by
  classical
  intro prune low u d hu hd
  let c := u * d / 8
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨M, hM⟩ := low c hc
  obtain ⟨N, hN⟩ := exists_nat_ge ((M : ℝ) / c)
  refine ⟨N, ?_⟩
  intro S hS hcap
  by_contra! many
  obtain ⟨T, _, cap, size, deg⟩ := prune S u d hu hd hcap many
  have bound := (div_le_iff₀ hc).mp (hN.trans (Nat.cast_le.mpr hS))
  have hT : M ≤ T.card := by
    exact_mod_cast (bound.trans (by simpa [c, mul_comm] using size) :
      (M : ℝ) ≤ T.card)
  obtain ⟨a, ha, hsmall⟩ := hM T hT cap
  exact (not_lt_of_ge (deg a ha)) hsmall

end OMA.R_Erdos101_erdos_101_R21_H2_R3_H1_R1_H1_R1
