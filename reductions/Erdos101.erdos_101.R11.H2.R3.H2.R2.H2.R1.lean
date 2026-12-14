import OMAReductions.R_Erdos101_erdos_101_R11_H2_R3_H2_R2

namespace OMA.R_Erdos101_erdos_101_R11_H2_R3_H2_R2_H2_R1

open scoped Classical

/-- Peeling a dense family of fourfold points leaves a large subarrangement
in which every surviving line has large incidence degree. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ M : ℕ, ∃ N : ℕ, ∀ L V : Finset (ℝ × ℝ),
    N ≤ L.card → Set.InjOn Prod.fst (L : Set (ℝ × ℝ)) →
    (∀ p ∈ V, (L.filter (fun l => p.2 = l.1 * p.1 + l.2)).card = 4) →
    δ * (L.card : ℝ) ^ 2 ≤ V.card →
    ∃ A B : Finset (ℝ × ℝ), A ⊆ L ∧ M ≤ A.card ∧ B ⊆ V ∧
      (∀ p ∈ B, (A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card = 4) ∧
      ∀ l ∈ A, δ * (A.card : ℝ) / 2 ≤
        ((B.filter (fun p => p.2 = l.1 * p.1 + l.2)).card : ℝ)

/-- A large real arrangement of bounded multiplicity has a line carrying
few marked fourfold points relative to the number of lines. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ M : ℕ, ∀ A B : Finset (ℝ × ℝ), M ≤ A.card →
    Set.InjOn Prod.fst (A : Set (ℝ × ℝ)) →
    (∀ x y : ℝ, (A.filter (fun l => y = l.1 * x + l.2)).card ≤ 4) →
    (∀ p ∈ B, (A.filter (fun l => p.2 = l.1 * p.1 + l.2)).card = 4) →
    ∃ l ∈ A, ((B.filter (fun p => p.2 = l.1 * p.1 + l.2)).card : ℝ) <
      η * (A.card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R11_H2_R3_H2_R2.H2 := by
  classical
  intro peel low δ hδ
  obtain ⟨M, hm⟩ := low (δ / 2) (half_pos hδ)
  obtain ⟨N, hn⟩ := peel δ hδ M
  refine ⟨N, ?_⟩
  intro L V hN hi hmax hfour
  by_contra! hdense
  obtain ⟨A, B, hA, hM, _, hB, hdeg⟩ := hn L V hN hi hfour hdense
  obtain ⟨l, hl, hsmall⟩ := hm A B hM (hi.mono hA) (fun x y =>
    (Finset.card_le_card (Finset.filter_subset_filter _ hA)).trans (hmax x y)) hB
  linarith [hdeg l hl]

end OMA.R_Erdos101_erdos_101_R11_H2_R3_H2_R2_H2_R1
