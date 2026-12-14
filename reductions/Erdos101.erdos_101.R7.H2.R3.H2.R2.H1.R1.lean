import OMAReductions.R_Erdos101_erdos_101_R7_H2_R3_H2_R2

namespace OMA.R_Erdos101_erdos_101_R7_H2_R3_H2_R2_H1_R1

open scoped Classical Finset

/- Each block contributes an edge-disjoint clique, so destroying all cliques
requires at least one deleted edge per block. Apply clique removal. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℕ,
    ∀ (V E : Type) (W : Finset V) (A : Finset E) (I : V → E → Prop),
      K ≤ W.card →
      (∀ L ∈ A, (W.filter (fun z => I z L)).card = 4) →
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ L ∈ A, ∀ M ∈ A,
        I x L → I y L → I x M → I y M → L = M) →
      c * (W.card : ℝ) ^ 2 ≤ A.card →
      let J := fun x y => x ≠ y ∧ ∃ L ∈ A, I x L ∧ I y L
      let Q := ((W ×ˢ W) ×ˢ (W ×ˢ W)).filter (fun t =>
        J t.1.1 t.1.2 ∧ J t.1.1 t.2.1 ∧ J t.1.1 t.2.2 ∧
        J t.1.2 t.2.1 ∧ J t.1.2 t.2.2 ∧ J t.2.1 t.2.2)
      δ * (W.card : ℝ) ^ 4 ≤ Q.card

/- Discard cliques with a triple on one block. There are only O(n³) such
copies. Average over ordered centers and charge at most twelve ordered
opposite pairs to each four-point secant. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℕ,
    ∀ (V E : Type) (W : Finset V) (A : Finset E) (I : V → E → Prop),
      K ≤ W.card →
      (∀ L ∈ A, (W.filter (fun z => I z L)).card = 4) →
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ L ∈ A, ∀ M ∈ A,
        I x L → I y L → I x M → I y M → L = M) →
      let J := fun x y => x ≠ y ∧ ∃ L ∈ A, I x L ∧ I y L
      let Q := ((W ×ˢ W) ×ˢ (W ×ˢ W)).filter (fun t =>
        J t.1.1 t.1.2 ∧ J t.1.1 t.2.1 ∧ J t.1.1 t.2.2 ∧
        J t.1.2 t.2.1 ∧ J t.1.2 t.2.2 ∧ J t.2.1 t.2.2)
      ε * (W.card : ℝ) ^ 4 ≤ Q.card →
      ∃ p ∈ W, ∃ q ∈ W, p ≠ q ∧ ∃ L₀ ∈ A, I p L₀ ∧ I q L₀ ∧
        ∃ (G : Finset V) (T : Finset E), G ⊆ W ∧ T ⊆ A ∧
          (∀ z ∈ G, ¬ I z L₀ ∧ (∃ L ∈ A, I p L ∧ I z L) ∧
            ∃ M ∈ A, I q M ∧ I z M) ∧
          (∀ L ∈ T, ¬ I p L ∧ ¬ I q L ∧ 2 ≤ (G.filter (fun z => I z L)).card) ∧
          δ * (W.card : ℝ) ^ 2 ≤ T.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R7_H2_R3_H2_R2.H1 := by
  intro count extract c hc
  obtain ⟨ε, hε, K, hK⟩ := count c hc
  obtain ⟨δ, hδ, N, hN⟩ := extract ε hε
  refine ⟨δ, hδ, max K N, ?_⟩
  intro V E W A I hn four unique dense
  apply hN V E W A I ((le_max_right _ _).trans hn) four unique
  exact hK V E W A I ((le_max_left _ _).trans hn) four unique dense

end OMA.R_Erdos101_erdos_101_R7_H2_R3_H2_R2_H1_R1
