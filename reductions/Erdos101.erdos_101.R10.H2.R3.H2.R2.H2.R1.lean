import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2

namespace OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R1

open scoped Classical

-- Project to (height, transverse coordinate). Record each line by its
-- leftmost and rightmost incident points. The strips exclude vertical sides.
def H1 : Prop :=
  ∀ U D : Finset (Fin 3 → ℝ),
    (∀ u ∈ U, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1) →
    (∀ n : Fin 3 → ℝ, (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) →
      (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card ≤ 4) →
    (∀ n ∈ D, (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) ∧
      (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 4) →
    ∀ (t : ℝ) (cut : Fin 3 → ℝ), StrictMono cut →
    (∀ n ∈ D, ∀ i : Fin 3,
      (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0 ∧
        (u 0 + t * u 1) / (1 - u 2) < cut i)).card = i.val + 1) →
    ∃ (P : Finset (ℝ × ℝ)) (E : Finset ((ℝ × ℝ) × (ℝ × ℝ))),
      P.card = U.card ∧ E.card = D.card ∧ E ⊆ P ×ˢ P ∧
      (∀ a b : ℝ, (P.filter (fun p => p.2 = a * p.1 + b)).card ≤ 4) ∧
      (∀ x : ℝ, (P.filter (fun p => p.1 = x)).card ≤ 4) ∧
      ∀ e ∈ E, e.1.1 < e.2.1 ∧ ∃ a b : ℝ,
        e.1.2 = a * e.1.1 + b ∧ e.2.2 = a * e.2.1 + b ∧
        (P.filter (fun p => p.2 = a * p.1 + b)).card = 4

-- Two applications of Cauchy-Schwarz to common neighborhoods.
-- Repeated vertices are included, so no lower-order correction is needed.
def H2 : Prop :=
  ∀ (P : Finset (ℝ × ℝ)) (E : Finset ((ℝ × ℝ) × (ℝ × ℝ))),
    E ⊆ P ×ˢ P → ∀ δ : ℝ, 0 < δ → δ * (P.card : ℝ) ^ 2 ≤ E.card →
    δ ^ 4 * (P.card : ℝ) ^ 4 ≤
      (((E ×ˢ E).filter (fun q => (q.1.1, q.2.2) ∈ E ∧ (q.2.1, q.1.2) ∈ E)).card : ℝ)

-- Count ordered quadrilaterals with four rich sides.
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (P : Finset (ℝ × ℝ))
    (E : Finset ((ℝ × ℝ) × (ℝ × ℝ))), N ≤ P.card → E ⊆ P ×ˢ P →
    (∀ a b : ℝ, (P.filter (fun p => p.2 = a * p.1 + b)).card ≤ 4) →
    (∀ x : ℝ, (P.filter (fun p => p.1 = x)).card ≤ 4) →
    (∀ e ∈ E, e.1.1 < e.2.1 ∧ ∃ a b : ℝ,
      e.1.2 = a * e.1.1 + b ∧ e.2.2 = a * e.2.1 + b ∧
      (P.filter (fun p => p.2 = a * p.1 + b)).card = 4) →
    (((E ×ˢ E).filter (fun q => (q.1.1, q.2.2) ∈ E ∧ (q.2.1, q.1.2) ∈ E)).card : ℝ)
      < ε * (P.card : ℝ) ^ 4

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2.H2 := by
  intro project cycles sparse δ hδ
  obtain ⟨N, bound⟩ := sparse (δ ^ 4) (pow_pos hδ 4)
  refine ⟨N, ?_⟩
  intro U D hN hs hm hd t cut hc hstrip
  obtain ⟨P, E, hp, he, hsub, hline, hvert, hedge⟩ :=
    project U D hs hm hd t cut hc hstrip
  rw [← hp, ← he]
  by_contra! dense
  exact (not_lt_of_ge (cycles P E hsub δ hδ dense))
    (bound P E (hp.symm ▸ hN) hsub hline hvert hedge)

end OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R1
