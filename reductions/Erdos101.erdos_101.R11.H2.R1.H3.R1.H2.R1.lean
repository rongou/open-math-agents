import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1_H3_R1

namespace OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R1_H2_R1

open scoped Classical

/-- A random four-colouring retains a fraction 3/32 of the edges.
Peeling vertices of degree below δn/16 then costs at most δn²/16 edges. -/
def H1 : Prop :=
  ∀ (α : Type) [DecidableEq α] (V : Finset α) (E : Finset (Finset α))
    (n : ℕ) (δ : ℝ), 0 < n → 0 < δ → V.card ≤ n →
    (∀ F ∈ E, F ⊆ V ∧ F.card = 4) → δ * (n : ℝ)^2 ≤ E.card →
    ∃ (c : α → Fin 4) (W : Finset α) (D : Finset (Finset α)),
      W.Nonempty ∧ W ⊆ V ∧ D ⊆ E ∧
      (∀ F ∈ D, F ⊆ W ∧ Set.InjOn c (F : Set α)) ∧
      ∀ x ∈ W, δ * n / 16 ≤ ((D.filter (fun F => x ∈ F)).card : ℝ)

/-- In a four-partite configuration supported by seed trisecants,
some vertex has sublinear degree in the rainbow four-point lines. -/
def H2 : Prop :=
  let aligned := fun (F : Finset ℂ) =>
    ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0
  ∀ τ : ℝ, 0 < τ → ∃ N : ℕ, ∀ (Z S W : Finset ℂ) (c : ℂ → Fin 4)
    (D : Finset (Finset ℂ)), N ≤ Z.card → S ⊆ Z → S.card ^ 4 ≤ Z.card ^ 3 →
    (∀ F : Finset ℂ, F ⊆ Z → F.card = 5 → ¬ aligned F) →
    W.Nonempty → W ⊆ Z \ S →
    (∀ x ∈ W, Z.card ≤
      ((S.powersetCard 3).filter (fun T => aligned (insert x T))).card ^ 5) →
    (∀ F ∈ D, F ⊆ W ∧ F.card = 4 ∧ aligned F ∧ Set.InjOn c (F : Set ℂ)) →
    ∃ x ∈ W, ((D.filter (fun F => x ∈ F)).card : ℝ) < τ * Z.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R1.H2 := by
  classical
  intro extract sparse ε hε _
  obtain ⟨N, hN⟩ := sparse (ε / 16) (by positivity)
  refine ⟨max N 1, ?_⟩
  intro Z S hn hs hsize h5 hseed
  by_contra! hdense
  obtain ⟨c, W, D, hW, hw, hD, hr, hdeg⟩ :=
    extract ℂ (Z \ S) _ Z.card ε (by omega) hε
      (Finset.card_le_card Finset.sdiff_subset)
      (fun F hf => Finset.mem_powersetCard.mp (Finset.mem_filter.mp hf).1) hdense
  obtain ⟨x, hx, hlt⟩ := hN Z S W c D (by omega) hs hsize h5 hW hw
    (fun x hx => hseed x (hw hx)) (by
      intro F hf
      obtain ⟨hm, ha⟩ := Finset.mem_filter.mp (hD hf)
      exact ⟨(hr F hf).1, (Finset.mem_powersetCard.mp hm).2, ha, (hr F hf).2⟩)
  linarith [hdeg x hx]

end OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R1_H2_R1
