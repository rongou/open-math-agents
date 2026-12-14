import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3_H2_R2_H2_R1

namespace OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R2_H2_R1_H2_R1

open EuclideanGeometry Finset
open scoped Classical

-- A primal point (x,y) gives the dual graph v = x*u + y.
-- Four ordered points yield a distinct common vertex of four graphs.
def H1 : Prop :=
  ∀ (V : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)) (t : ℝ),
    NonCollinearFor 5 (V : Set ℝ²) →
      (∀ q ∈ Q, q.1 ∈ V ∧ q.2.1 ∈ V ∧ q.2.2.1 ∈ V ∧ q.2.2.2 ∈ V ∧
        q.1 0 < q.2.1 0 ∧ q.2.1 0 < t ∧ t < q.2.2.1 0 ∧ q.2.2.1 0 < q.2.2.2 0 ∧
        (∃ α : ℝ, 0 < α ∧ α < 1 ∧ q.2.1 = AffineMap.lineMap q.1 q.2.2.1 α) ∧
        (∃ β : ℝ, 0 < β ∧ β < 1 ∧ q.2.2.1 = AffineMap.lineMap q.2.1 q.2.2.2 β)) →
    ∃ (L P : Finset (ℝ × ℝ)), L.card ≤ V.card ∧ Q.card ≤ P.card ∧
      (∀ m : ℝ, (L.filter (fun l => l.1 = m)).card ≤ 4) ∧
      (∀ u v : ℝ, (L.filter (fun l => l.1 * u + l.2 = v)).card ≤ 4) ∧
      ∀ p ∈ P,
        2 ≤ (L.filter (fun l => l.1 < t ∧ l.1 * p.1 + l.2 = p.2)).card ∧
        2 ≤ (L.filter (fun l => t < l.1 ∧ l.1 * p.1 + l.2 = p.2)).card

-- Bound the overlap of the double vertices from two slope-separated families.
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
    ∀ (n : ℕ) (L P : Finset (ℝ × ℝ)) (t : ℝ), N ≤ n → L.card ≤ n →
      (∀ m : ℝ, (L.filter (fun l => l.1 = m)).card ≤ 4) →
      (∀ u v : ℝ, (L.filter (fun l => l.1 * u + l.2 = v)).card ≤ 4) →
      (∀ p ∈ P,
        2 ≤ (L.filter (fun l => l.1 < t ∧ l.1 * p.1 + l.2 = p.2)).card ∧
        2 ≤ (L.filter (fun l => t < l.1 ∧ l.1 * p.1 + l.2 = p.2)).card) →
      (P.card : ℝ) < δ * (n : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R2_H2_R1.H2 := by
  intro dual bound δ hδ
  obtain ⟨N, hN⟩ := bound δ hδ
  refine ⟨N, ?_⟩
  intro V Q t hn hV hQ
  obtain ⟨L, P, hl, hp, hs, hm, hv⟩ := dual V Q t hV hQ
  exact lt_of_le_of_lt (by exact_mod_cast hp) (hN V.card L P t hn hl hs hm hv)

end OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R2_H2_R1_H2_R1
