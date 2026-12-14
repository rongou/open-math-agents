import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R3

namespace OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R3_H2_R1

open scoped Classical

/-- Slice a dense family into four separated projection intervals.
Order the points by a generic linear functional and split into k balanced blocks.
Lines using a block twice charge distinct pairs within blocks. After discarding
these, pigeonhole the four occupied blocks and place cuts between them. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (P : Finset (Fin 2 → ℝ)) (C : Finset (Fin 3 → ℝ)), N ≤ P.card →
    (∀ n ∈ C, (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) ∧
      (P.filter (fun p => n 0 * p 0 + n 1 * p 1 + n 2 = 0)).card = 4) →
    ε * (P.card : ℝ) ^ 2 ≤ C.card →
    ∃ (S : Finset (Fin 3 → ℝ)) (t a b d : ℝ), S ⊆ C ∧ δ * (P.card : ℝ) ^ 2 ≤ S.card ∧
      ∀ n ∈ S, ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P, ∃ s ∈ P,
        (∀ x ∈ [p,q,r,s], n 0 * x 0 + n 1 * x 1 + n 2 = 0) ∧
        p 0 + t*p 1 < a ∧ a < q 0 + t*q 1 ∧ q 0 + t*q 1 < b ∧
        b < r 0 + t*r 1 ∧ r 0 + t*r 1 < d ∧ d < s 0 + t*s 1

/-- Four transversal incidences across three fixed parallel cuts have zero
quadratic density under the global cap of four points per line. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
    ∀ (P : Finset (Fin 2 → ℝ)) (S : Finset (Fin 3 → ℝ)) (t a b d : ℝ), N ≤ P.card →
    (∀ n : Fin 3 → ℝ, (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) →
      (P.filter (fun p => n 0 * p 0 + n 1 * p 1 + n 2 = 0)).card ≤ 4) →
    (∀ n ∈ S, n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) →
    (∀ n ∈ S, ∃ p ∈ P, ∃ q ∈ P, ∃ r ∈ P, ∃ s ∈ P,
        (∀ x ∈ [p,q,r,s], n 0 * x 0 + n 1 * x 1 + n 2 = 0) ∧
        p 0 + t*p 1 < a ∧ a < q 0 + t*q 1 ∧ q 0 + t*q 1 < b ∧
        b < r 0 + t*r 1 ∧ r 0 + t*r 1 < d ∧ d < s 0 + t*s 1) →
    (S.card : ℝ) < δ * (P.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R3.H2 := by
  intro extract sparse η c hη _
  obtain ⟨δ, hδ, M, hm⟩ := extract η hη
  obtain ⟨N, hn⟩ := sparse δ hδ
  refine ⟨max M N, ?_⟩
  intro P W C D hsize hcap hC _ _ _ _ _ _ _
  by_contra! hdense
  obtain ⟨S, t, a, b, d, hSC, hlarge, hcuts⟩ :=
    hm P C (le_trans (le_max_left _ _) hsize) hC hdense
  exact (not_lt_of_ge hlarge) (hn P S t a b d (le_trans (le_max_right _ _) hsize)
    hcap (fun n h => (hC n (hSC h)).1) hcuts)

end OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R3_H2_R1
