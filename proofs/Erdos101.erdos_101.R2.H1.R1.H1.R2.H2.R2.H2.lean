import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R2
-- Credit: @Pascallisch
-- H2 := ∀ δ : ℝ, 0 < δ →     ∀ (S : Finset ℝ²) (T : Finset (S × S × S)),       1 ≤ S.card →       (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →       δ * (S.card : ℝ) ^ 2 ≤ T.card →       ∃ y₀ : S,         δ * S.card ≤ (T.filter (fun e => e.2.1 = y₀)).card ∧         ((T.filter (fun e => e.2.1 = y₀)).image (fun e => e.1)).card =           (T.filter (fun e => e.2.1 = y₀)).card

open Finset in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2.H2 := by
  intro δ hδ S T hS hinj hT
  have hsum : (T.card : ℝ) = ∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ) := by
    rw [card_eq_sum_card_fiberwise (f := fun e => e.2.1) (t := univ) (fun _ _ => mem_univ _)]
    push_cast
    rfl
  have hex : ∃ y₀ : S, δ * S.card ≤ (T.filter (fun e => e.2.1 = y₀)).card := by
    by_contra h
    push_neg at h
    have hne : (univ : Finset S).Nonempty := by
      rw [univ_nonempty_iff]
      obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < S.card)
      exact ⟨⟨x, hx⟩⟩
    have hlt : ∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ) < ∑ _y : S, δ * S.card :=
      sum_lt_sum_of_nonempty hne (fun y _ => h y)
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] at hlt
    nlinarith
  obtain ⟨y₀, hy⟩ := hex
  refine ⟨y₀, hy, ?_⟩
  apply card_image_of_injOn
  intro e he e' he' heq
  simp only [coe_filter, Set.mem_setOf_eq] at he he'
  apply hinj he.1 he'.1
  simp only at heq ⊢
  rw [heq, he.2, he'.2]
