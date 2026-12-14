import OMAReductions.R_Erdos101_erdos_101_R21_H2_R3

namespace OMA.R_Erdos101_erdos_101_R21_H2_R3_H1_R1

open EuclideanGeometry
open scoped Classical

-- Few points support a pencil of linearly many distinct four-point lines.
def H1 : Prop :=
  ∀ u d : ℝ, 0 < u → 0 < d → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    NonCollinearFor 5 (S : Set ℝ²) →
    ((S.filter (fun a => u * (S.card : ℝ) ≤
      {L ∈ linesWithPointsFor 4 (S : Set ℝ²) | a ∈ L}.ncard)).card : ℝ)
      < d * S.card

-- Each four-point line through a contributes at most three other points.
def H2 : Prop :=
  ∀ (S : Finset ℝ²) (a : ℝ²), a ∈ S →
    (S.filter (fun b => a ≠ b ∧ line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card ≤
      3 * {L ∈ linesWithPointsFor 4 (S : Set ℝ²) | a ∈ L}.ncard

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R21_H2_R3.H1 := by
  classical
  intro sparse degree t d ht hd
  obtain ⟨N, hN⟩ := sparse (t / 3) d (by positivity) hd
  refine ⟨max N 1, ?_⟩
  intro S hS hcap
  have hn : 0 < (S.card : ℝ) := by
    exact_mod_cast (le_max_right N 1).trans hS
  have h := hN S ((le_max_left N 1).trans hS) hcap
  let A := S.filter (fun a => t / 3 * (S.card : ℝ) ≤
    {L ∈ linesWithPointsFor 4 (S : Set ℝ²) | a ∈ L}.ncard)
  have bound : (A.card : ℝ) * S.card < d * (S.card : ℝ) ^ 2 := by
    simpa [pow_two, mul_assoc] using mul_lt_mul_of_pos_right h hn
  apply lt_of_le_of_lt _ bound
  rw [← Nat.cast_mul, ← Finset.card_product]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro e he
  obtain ⟨hem, hf⟩ := Finset.mem_filter.mp he
  obtain ⟨ha, hc⟩ := Finset.mem_product.mp hem
  apply Finset.mem_product.mpr
  refine ⟨Finset.mem_filter.mpr ⟨ha, ?_⟩, hc⟩
  have hs := Finset.card_le_card (show
      S.filter (fun b => e.1 ≠ e.2 ∧ e.1 ≠ b ∧ b ≠ e.2 ∧
        line[ℝ, e.1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b, e.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, e.1, b] ≠ line[ℝ, b, e.2]) ⊆
      S.filter (fun b => e.1 ≠ b ∧ line[ℝ, e.1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²)) from by
        intro b hb
        obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hb
        exact Finset.mem_filter.mpr ⟨hm, hp.2.1, hp.2.2.2.1⟩)
  have count := hs.trans (degree S e.1 ha)
  have count' := Nat.cast_le (α := ℝ) |>.mpr count
  push_cast at count'
  linarith

end OMA.R_Erdos101_erdos_101_R21_H2_R3_H1_R1
