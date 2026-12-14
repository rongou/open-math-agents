import OMAReductions.R_Erdos101_erdos_101_R7_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R1_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Dense endpoint pairs supply quadratically many transversal secants. Each
gives an edge-disjoint triangle across three strips, so triangle removal
supplies cubically many triangles after the original collinear ones are discarded. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ,
    ∀ W : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
      ∀ a b c : ℝ, a < b → b < c →
        let A := W.filter (fun p => p 0 < a)
        let B := W.filter (fun s => c ≤ s 0)
        let passes := fun (p s u : ℝ²) =>
          (s 0 - p 0) * (u 1 - p 1) = (s 1 - p 1) * (u 0 - p 0)
        let rich := fun (p s : ℝ²) =>
          (∃ q ∈ W, a ≤ q 0 ∧ q 0 < b ∧ passes p s q) ∧
          (∃ r ∈ W, b ≤ r 0 ∧ r 0 < c ∧ passes p s r)
        let col := fun (p s u : ℝ²) =>
          (s 0 - p 0) * (u 1 - p 1) = (s 1 - p 1) * (u 0 - p 0)
        let edge := fun (x y : ℝ²) => ∃ p ∈ W, ∃ q ∈ W, ∃ r ∈ W, ∃ s ∈ W,
          p 0 < a ∧ a ≤ q 0 ∧ q 0 < b ∧ b ≤ r 0 ∧ r 0 < c ∧ c ≤ s 0 ∧
          col p s q ∧ col p s r ∧ col p s x ∧ col p s y
        let triangles := ((W ×ˢ W) ×ˢ W).filter (fun t =>
          let x := t.1.1
          let y := t.1.2
          let z := t.2
          x 0 < a ∧ a ≤ y 0 ∧ y 0 < b ∧ c ≤ z 0 ∧
          ¬ col x z y ∧ edge x y ∧ edge y z ∧ edge x z)
        δ * (W.card : ℝ) ^ 2 ≤ (((A ×ˢ A).filter (fun pq => pq.1 ≠ pq.2 ∧ δ * (W.card : ℝ) ≤
          (B.filter (fun s => rich pq.1 s ∧ rich pq.2 s)).card)).card : ℝ) →
          γ * (W.card : ℝ) ^ 3 ≤ triangles.card

/-- In the four prescribed parallel directions setting, noncollinear
triangles with all three sides supported on transversal secants are sparse. -/
def H2 : Prop :=
  ∀ η γ : ℝ, 0 < η → 0 < γ → ∃ N : ℕ,
    ∀ (W : Finset ℝ²) (lam : ℝ), N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
      lam ≠ 0 → lam ≠ 1 →
      (∀ f ∈ ({fun p : ℝ² => p 0, fun p => p 1, fun p => p 1 - p 0,
        fun p => p 1 - lam * p 0} : Finset (ℝ² → ℝ)),
        ∃ C : Finset ℝ, η * (W.card : ℝ) ≤ C.card ∧
          ∀ t ∈ C, 3 ≤ (W.filter (fun p => f p = t)).card) →
      ∀ a b c : ℝ, a < b → b < c →
        let col := fun (p s u : ℝ²) =>
          (s 0 - p 0) * (u 1 - p 1) = (s 1 - p 1) * (u 0 - p 0)
        let edge := fun (x y : ℝ²) => ∃ p ∈ W, ∃ q ∈ W, ∃ r ∈ W, ∃ s ∈ W,
          p 0 < a ∧ a ≤ q 0 ∧ q 0 < b ∧ b ≤ r 0 ∧ r 0 < c ∧ c ≤ s 0 ∧
          col p s q ∧ col p s r ∧ col p s x ∧ col p s y
        let triangles := ((W ×ˢ W) ×ˢ W).filter (fun t =>
          let x := t.1.1
          let y := t.1.2
          let z := t.2
          x 0 < a ∧ a ≤ y 0 ∧ y 0 < b ∧ c ≤ z 0 ∧
          ¬ col x z y ∧ edge x y ∧ edge y z ∧ edge x z)
        (triangles.card : ℝ) < γ * (W.card : ℝ) ^ 3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R1_H2_R1.H2 := by
  intro extract sparse η δ hη hδ
  obtain ⟨γ, hγ, N, lower⟩ := extract δ hδ
  obtain ⟨M, upper⟩ := sparse η γ hη hγ
  refine ⟨max N M, ?_⟩
  intro W lam hn hnc h0 h1 hf a b c hab hbc
  apply lt_of_not_ge
  intro dense
  exact (upper W lam ((le_max_right N M).trans hn) hnc h0 h1 hf a b c hab hbc).not_ge
    (lower W ((le_max_left N M).trans hn) hnc a b c hab hbc dense)

end OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R1_H2_R1_H2_R1
