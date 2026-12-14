import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R3

/-! A minimum-degree reduction for the ordered four-point secant graph. -/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R3_H2_R2

open EuclideanGeometry
open scoped Classical Finset

/-- Pruning low-degree vertices on either side of a dense bipartite graph
leaves a nonempty subgraph with linear minimum degree on both sides. -/
def H1 : Prop :=
  ∀ (k n : ℕ) (X Y : Finset ℝ²) (R : ℝ² → ℝ² → Prop),
    0 < n → X.card ≤ n → Y.card ≤ n →
    n ^ 2 ≤ k * ((X ×ˢ Y).filter (fun e => R e.1 e.2)).card →
    ∃ P ⊆ X, ∃ Q ⊆ Y, P.Nonempty ∧ Q.Nonempty ∧
      (∀ x ∈ P, n ≤ 4 * k * (Q.filter (R x)).card) ∧
      (∀ y ∈ Q, n ≤ 4 * k * (P.filter (fun x => R x y)).card)

/-- In every pair of nonempty endpoint subsets, some endpoint has few
secants to the opposite subset passing through both intermediate blocks. -/
def H2 : Prop :=
  ∀ d C : ℕ, ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ u ∈ B, ∃ v ∈ B,
      a ≠ b ∧ u ≠ v ∧ line[ℝ,a,b] ≠ line[ℝ,u,v] ∧
      p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,u,v]) →
    ∀ f : ℝ² →ₗ[ℝ] ℝ, ∀ U : Fin 4 → Finset ℝ², (∀ i, U i ⊆ T) →
    (∀ i j, i < j → ∀ p ∈ U i, ∀ q ∈ U j, f p < f q) →
    ∀ P ⊆ U 0, ∀ Q ⊆ U 3, P.Nonempty → Q.Nonempty →
    let R := fun x y : ℝ² =>
      (∃ p ∈ U 1, p ∈ line[ℝ,x,y]) ∧ (∃ q ∈ U 2, q ∈ line[ℝ,x,y])
    (∃ x ∈ P, d * (Q.filter (R x)).card < T.card) ∨
    (∃ y ∈ Q, d * (P.filter (fun x => R x y)).card < T.card)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R3.H2 := by
  intro prune peel k C
  obtain ⟨N, hN⟩ := peel (4 * k) C
  refine ⟨max N 1, ?_⟩
  intro T B hn hnc hBT hb hg f U hU ho
  by_contra! dense
  let R := fun x y : ℝ² =>
    (∃ p ∈ U 1, p ∈ line[ℝ,x,y]) ∧ (∃ q ∈ U 2, q ∈ line[ℝ,x,y])
  obtain ⟨P, hP, Q, hQ, pne, qne, left, right⟩ :=
    prune k T.card (U 0) (U 3) R ((le_max_right N 1).trans hn)
      (Finset.card_le_card (hU 0)) (Finset.card_le_card (hU 3)) (by convert dense using 3 <;> first | rfl | apply Finset.filter_congr_decidable)
  rcases hN T B ((le_max_left N 1).trans hn) hnc hBT hb hg f U hU ho
      P hP Q hQ pne qne with ⟨x, hx, low⟩ | ⟨y, hy, low⟩
  · exact (Nat.not_lt_of_ge (left x hx)) (by convert low using 3 <;> apply Finset.filter_congr_decidable)
  · exact (Nat.not_lt_of_ge (right y hy)) (by convert low using 3 <;> apply Finset.filter_congr_decidable)

end OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R3_H2_R2
