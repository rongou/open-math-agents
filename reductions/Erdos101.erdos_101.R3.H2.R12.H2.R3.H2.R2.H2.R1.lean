import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R3_H2_R2

/-! Counting seed-free four-point lines in ordered secant configurations. -/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R3_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical Finset

/-- Dense minimum degrees force quadratically many distinct four-point lines.
Each endpoint pair determines its line, and seed-incident lines cost at most
one line per choice of a seed and a second point. -/
def H1 : Prop :=
  ∀ (d C : ℕ), ∃ M : ℕ, ∀ T B : Finset ℝ², M ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    ∀ f : ℝ² →ₗ[ℝ] ℝ, ∀ U : Fin 4 → Finset ℝ², (∀ i, U i ⊆ T) →
    (∀ i j, i < j → ∀ p ∈ U i, ∀ q ∈ U j, f p < f q) →
    ∀ P ⊆ U 0, ∀ Q ⊆ U 3, P.Nonempty → Q.Nonempty →
    let R := fun x y : ℝ² =>
      (∃ p ∈ U 1, p ∈ line[ℝ,x,y]) ∧ (∃ q ∈ U 2, q ∈ line[ℝ,x,y])
    (∀ x ∈ P, T.card ≤ d * (Q.filter (R x)).card) →
    (∀ y ∈ Q, T.card ≤ d * (P.filter (fun x => R x y)).card) →
    ∃ L : Finset (AffineSubspace ℝ ℝ²), (∀ l ∈ L, ∃ S ⊆ T, S.card = 4 ∧ (∀ p ∈ S, p ∈ l) ∧ (∀ b ∈ B, b ∉ l)) ∧
      T.card ^ 2 ≤ (2 * d ^ 2) * L.card

/-- Seed-free four-point lines in a two-secant-generated configuration
have subquadratic cardinality. -/
def H2 : Prop :=
  ∀ d C : ℕ, ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ u ∈ B, ∃ v ∈ B,
      a ≠ b ∧ u ≠ v ∧ line[ℝ,a,b] ≠ line[ℝ,u,v] ∧
      p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,u,v]) →
    ∀ L : Finset (AffineSubspace ℝ ℝ²), (∀ l ∈ L, ∃ S ⊆ T, S.card = 4 ∧ (∀ p ∈ S, p ∈ l) ∧ (∀ b ∈ B, b ∉ l)) →
      d * L.card < T.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R3_H2_R2.H2 := by
  intro extract sparse d C
  obtain ⟨M, hm⟩ := extract d C
  obtain ⟨N, hn⟩ := sparse (2 * d ^ 2) C
  refine ⟨max M N, ?_⟩
  intro T B hT hnc hBT hb hg f U hU ho P hP Q hQ pne qne
  by_contra dense
  obtain ⟨L, hL, lower⟩ := hm T B ((le_max_left M N).trans hT) hnc hBT hb
    f U hU ho P hP Q hQ pne qne
      (fun x hx => Nat.le_of_not_gt fun h => dense (Or.inl ⟨x, hx, h⟩))
      (fun y hy => Nat.le_of_not_gt fun h => dense (Or.inr ⟨y, hy, h⟩))
  exact (Nat.not_lt_of_ge lower) (hn T B ((le_max_right M N).trans hT) hnc hBT hb hg L hL)

end OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R3_H2_R2_H2_R1
