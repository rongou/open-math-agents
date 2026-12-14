import OMAReductions.R_Erdos101_erdos_101_R12_H2_R3_H2_R3

namespace OMA.R_Erdos101_erdos_101_R12_H2_R3_H2_R3_H2_R2

open EuclideanGeometry
open scoped Classical Finset

def H1 : Prop :=
  ∀ (δ : ℝ), 0 < δ → ∀ (U : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
    0 < U.card → (∀ q ∈ Q, ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ⊆ U) →
    δ * (U.card : ℝ) ^ 2 ≤ Q.card →
    ∃ T ⊆ Q, T.Nonempty ∧ ∀ x ∈ U,
      (T.filter (fun q => x ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))).Nonempty →
      δ * U.card ≤ ((T.filter (fun q => x ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))).card : ℝ)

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
      Q.Nonempty → ∃ x ∈ U, (Q.filter (fun q => x ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))).Nonempty ∧
        ((Q.filter (fun q => x ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²))).card : ℝ) < δ * U.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R12_H2_R3_H2_R3.H2 := by
  intro peel thin δ hδ
  obtain ⟨N, hN⟩ := thin δ hδ
  refine ⟨max 1 N, ?_⟩
  intro A B C D Q U hn h01 h02 h03 h12 h13 h23 hfive hq hu hs
  by_contra! hdense
  have hpos : 0 < U.card := le_trans (le_max_left 1 N) hn
  obtain ⟨T, hT, hne, hdeg⟩ := peel δ hδ U Q hpos (by
    intro q hmem x hx
    obtain ⟨ha, hb, hc, hd, _⟩ := hq q hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      simp [U, Finset.mem_union, ha, hb, hc, hd]) hdense
  obtain ⟨u,v,a,b,c,hcut⟩ := hs
  obtain ⟨x,hx,hactive,hsmall⟩ := hN A B C D T (le_trans (le_max_right 1 N) hn)
    h01 h02 h03 h12 h13 h23 hfive (fun q h => hq q (hT h))
    (fun q h r k => hu q (hT h) r (hT k))
    ⟨u,v,a,b,c,fun q h => hcut q (hT h)⟩ hne
  exact (not_lt_of_ge (hdeg x hx hactive)) hsmall

end OMA.R_Erdos101_erdos_101_R12_H2_R3_H2_R3_H2_R2
