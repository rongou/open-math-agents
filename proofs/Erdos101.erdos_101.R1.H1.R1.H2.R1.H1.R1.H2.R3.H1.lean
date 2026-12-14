import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H2_R3

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H1.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H2.R1.H1.R3
-- Credit: @gitcommit90
-- H1 := ∀ τ : ℝ, 0 < τ →     ∀ S T : Finset ℝ², T ⊆ S →     ∀ F : MvPolynomial (Fin 2) ℝ,       τ * S.card ≤ T.card →       (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ A.card ∧         ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧           2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) F = 0)).card) →       ∃ I : Finset (ℝ² × AffineSubspace ℝ ℝ²),         τ ^ 2 * (S.card : ℝ) ^ 2 ≤ I.card ∧         ∀ e ∈ I, e.1 ∈ T ∧ e.1 ∈ e.2 ∧ e.2 ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧           2 ≤ (S.filter (fun x => x ∈ e.2 ∧ eval (fun i => x i) F = 0)).card

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H2_R3.H1 := by
  classical
  intro τ hτ S T hTS F hT h
  choose A hA using h
  refine ⟨T.attach.biUnion (fun p => (A p.1 p.2).image (fun L => (p.1, L))), ?_, ?_⟩
  · have hcard : (T.attach.biUnion (fun p => (A p.1 p.2).image (fun L => (p.1, L)))).card =
        ∑ p ∈ T.attach, (A p.1 p.2).card := by
      rw [Finset.card_biUnion]
      · exact Finset.sum_congr rfl (fun p _ =>
          Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).2))
      · intro p _ q _ hpq
        refine Finset.disjoint_left.mpr ?_
        intro e he he'
        rw [Finset.mem_image] at he he'
        obtain ⟨L, _, rfl⟩ := he
        obtain ⟨L', _, h'⟩ := he'
        exact hpq (Subtype.ext (Prod.mk.inj h').1.symm)
    rw [hcard]
    push_cast
    have hsum : (T.card : ℝ) * (τ * S.card) ≤ ∑ p ∈ T.attach, ((A p.1 p.2).card : ℝ) := by
      have h1 := Finset.card_nsmul_le_sum T.attach (fun p => ((A p.1 p.2).card : ℝ))
        (τ * S.card) (fun p _ => (hA p.1 p.2).1)
      simpa using h1
    have h0 : 0 ≤ τ * (S.card : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hT h0]
  · intro e he
    rw [Finset.mem_biUnion] at he
    obtain ⟨p, _, he⟩ := he
    rw [Finset.mem_image] at he
    obtain ⟨L, hL, rfl⟩ := he
    obtain ⟨_, h2⟩ := hA p.1 p.2
    obtain ⟨h3, h4, h5⟩ := h2 L hL
    exact ⟨p.2, h3, h4, h5⟩
