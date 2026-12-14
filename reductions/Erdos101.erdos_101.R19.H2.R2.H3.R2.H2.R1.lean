import OMAReductions.R_Erdos101_erdos_101_R19_H2_R2_H3_R2

namespace OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R2_H2_R1

open scoped Classical

/- Encode each transversal by an ordered pair of its hits in full columns.
The two hits determine the transversal uniquely. -/
def H1 : Prop :=
  ∀ T L : Finset (ℝ × ℝ),
    (∀ l ∈ L, (T.filter (fun q => q.2 = l.1 * q.1 + l.2)).card = 4 ∧
      2 ≤ (T.filter (fun q => q.2 = l.1 * q.1 + l.2 ∧
        (T.filter (fun r => r.1 = q.1)).card = 3)).card) →
    ∃ E ⊆ T ×ˢ T, L.card ≤ E.card ∧
      ∀ e ∈ E, e.1.1 < e.2.1 ∧
        (T.filter (fun r => r.1 = e.1.1)).card = 3 ∧
        (T.filter (fun r => r.1 = e.2.1)).card = 3 ∧
        ∃ a b : ℝ, e.1.2 = a * e.1.1 + b ∧ e.2.2 = a * e.2.1 + b ∧
          (T.filter (fun q => q.2 = a * q.1 + b)).card = 4

/- Two applications of Cauchy-Schwarz to a bipartite adjacency matrix
give the fourth-power lower bound for labelled rectangle homomorphisms. -/
def H2 : Prop :=
  ∀ (T : Finset (ℝ × ℝ)) (E : Finset ((ℝ × ℝ) × (ℝ × ℝ))), E ⊆ T ×ˢ T →
    ∀ δ : ℝ, 0 < δ → δ * (T.card : ℝ) ^ 2 ≤ E.card →
      δ ^ 4 * (T.card : ℝ) ^ 4 ≤
        ∑ p ∈ T ×ˢ T, ((T.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card : ℝ) ^ 2

/- Geometric common-neighbor estimate. Each rectangle has four connecting
secants, each with two further sample points, and all corners in full columns. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ T : Finset (ℝ × ℝ), M ≤ T.card →
    (∀ x : ℝ, (T.filter (fun q => q.1 = x)).card ≤ 3) →
    (∀ a b : ℝ, (T.filter (fun q => q.2 = a * q.1 + b)).card ≤ 4) →
    ∀ E ⊆ T ×ˢ T,
      (∀ e ∈ E, e.1.1 < e.2.1 ∧
        (T.filter (fun r => r.1 = e.1.1)).card = 3 ∧
        (T.filter (fun r => r.1 = e.2.1)).card = 3 ∧
        ∃ a b : ℝ, e.1.2 = a * e.1.1 + b ∧ e.2.2 = a * e.2.1 + b ∧
          (T.filter (fun q => q.2 = a * q.1 + b)).card = 4) →
      (∑ p ∈ T ×ˢ T, ((T.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card : ℝ) ^ 2) <
        ε * (T.card : ℝ) ^ 4

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R2.H2 := by
  intro encode rectangles sparse δ hδ
  obtain ⟨M, bound⟩ := sparse (δ ^ 4) (by positivity)
  refine ⟨M, ?_⟩
  intro T L size cols cap hits
  obtain ⟨E, sub, count, good⟩ := encode T L hits
  by_contra! dense
  have count' : (L.card : ℝ) ≤ E.card := by exact_mod_cast count
  exact (bound T size cols cap E sub good).not_ge
    (rectangles T E sub δ hδ (dense.trans count'))

end OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R2_H2_R1
