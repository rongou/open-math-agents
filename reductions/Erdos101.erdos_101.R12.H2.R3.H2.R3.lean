import OMAReductions.R_Erdos101_erdos_101_R12_H2_R3

-- Reduction Erdos101.erdos_101.R12.H2.R3.H2.R2 of step Erdos101.erdos_101.R12.H2.R3.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos101_erdos_101_R12_H2_R3_H2_R3

open EuclideanGeometry
open scoped Classical Finset

-- Select a dense subfamily with three common separating parallel lines.
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ,
    ∀ (P0 P1 P2 P3 : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
      let U := P0 ∪ P1 ∪ P2 ∪ P3
      M ≤ U.card →
      Disjoint P0 P1 → Disjoint P0 P2 → Disjoint P0 P3 →
      Disjoint P1 P2 → Disjoint P1 P3 → Disjoint P2 P3 →
      (∀ q ∈ Q,
        q.1 ∈ P0 ∧ q.2.1 ∈ P1 ∧ q.2.2.1 ∈ P2 ∧ q.2.2.2 ∈ P3 ∧
        ∃ t1 t2 : ℝ, 0 < t1 ∧ t1 < t2 ∧ t2 < 1 ∧
          q.2.1 = (1 - t1) • q.1 + t1 • q.2.2.2 ∧
          q.2.2.1 = (1 - t2) • q.1 + t2 • q.2.2.2) →
      (∀ q ∈ Q, ∀ r ∈ Q,
        2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
             ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card → q = r) →
      ρ * (U.card : ℝ) ^ 2 ≤ Q.card →
      ∃ T ⊆ Q, δ * (U.card : ℝ) ^ 2 ≤ T.card ∧
        ∃ u v a b c : ℝ, ∀ q ∈ T,
          let f := fun p : ℝ² => u * p 0 + v * p 1
          f q.1 < a ∧ a < f q.2.1 ∧ f q.2.1 < b ∧
          b < f q.2.2.1 ∧ f q.2.2.1 < c ∧ c < f q.2.2.2

-- Sparsity for lines meeting four ordered strips in their prescribed colors.
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
    ∀ (P0 P1 P2 P3 : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
      let U := P0 ∪ P1 ∪ P2 ∪ P3
      N ≤ U.card →
      Disjoint P0 P1 → Disjoint P0 P2 → Disjoint P0 P3 →
      Disjoint P1 P2 → Disjoint P1 P3 → Disjoint P2 P3 →
      (∀ G : Finset ℝ², G ⊆ U → G.card = 5 →
        ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G,
          (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0)) →
      (∀ q ∈ Q,
        q.1 ∈ P0 ∧ q.2.1 ∈ P1 ∧ q.2.2.1 ∈ P2 ∧ q.2.2.2 ∈ P3 ∧
        ∃ t1 t2 : ℝ, 0 < t1 ∧ t1 < t2 ∧ t2 < 1 ∧
          q.2.1 = (1 - t1) • q.1 + t1 • q.2.2.2 ∧
          q.2.2.1 = (1 - t2) • q.1 + t2 • q.2.2.2) →
      (∀ q ∈ Q, ∀ r ∈ Q,
        2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
             ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card → q = r) →
      (∃ u v a b c : ℝ, ∀ q ∈ Q,
          let f := fun p : ℝ² => u * p 0 + v * p 1
          f q.1 < a ∧ a < f q.2.1 ∧ f q.2.1 < b ∧
          b < f q.2.2.1 ∧ f q.2.2.1 < c ∧ c < f q.2.2.2) →
      (Q.card : ℝ) < δ * (U.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R12_H2_R3.H2 := by
  intro select sparse ρ hρ
  obtain ⟨δ, hδ, M, hM⟩ := select ρ hρ
  obtain ⟨N, hN⟩ := sparse δ hδ
  refine ⟨max M N, ?_⟩
  intro A B C D Q U hn h01 h02 h03 h12 h13 h23 hfive _ _ _ _ _ _ hq hu _ _
  by_contra! hdense
  obtain ⟨T, hsub, hlarge, hsep⟩ :=
    hM A B C D Q (le_trans (le_max_left _ _) hn)
      h01 h02 h03 h12 h13 h23 hq hu hdense
  exact (not_lt_of_ge hlarge) (hN A B C D T (le_trans (le_max_right _ _) hn)
    h01 h02 h03 h12 h13 h23 hfive (fun q h => hq q (hsub h))
    (fun q h r k => hu q (hsub h) r (hsub k)) hsep)

end OMA.R_Erdos101_erdos_101_R12_H2_R3_H2_R3
