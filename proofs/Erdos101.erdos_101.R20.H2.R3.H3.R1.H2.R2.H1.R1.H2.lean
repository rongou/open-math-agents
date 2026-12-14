import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R2_H1_R1

-- Step Erdos101.erdos_101.R20.H2.R3.H3.R1.H2.R2.H1.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R20.H2.R3.H3.R1.H2.R2.H1.R1
-- Credit: @MatEE404
-- H2 := choosing an ordered pair of x-coordinates of two points of U on each line of B gives
-- as many edges as lines, and the line is recovered from the edge.
-- Proof: on each line pick two points of U with increasing x-coordinate and map the line to
-- their x-coordinates. Since x is injective on T, the edge determines both points, and a line
-- through two distinct points is their affine span, so the map is injective on B. Its image is
-- E and the inverse function on B is f.

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H2_R2_H1_R1.H2 := by
  classical
  intro T U hUT hinj B hB
  have hpair : ∀ L ∈ B, ∃ p ∈ U, ∃ q ∈ U, p ∈ L ∧ q ∈ L ∧ p 0 < q 0 := by
    intro L hL
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (hB L hL).2
    simp only [Finset.mem_filter] at hp hq
    have hx : p 0 ≠ q 0 := fun h => hpq (hinj (hUT hp.1) (hUT hq.1) h)
    rcases lt_or_gt_of_ne hx with h | h
    · exact ⟨p, hp.1, q, hq.1, hp.2, hq.2, h⟩
    · exact ⟨q, hq.1, p, hp.1, hq.2, hp.2, h⟩
  have hline : ∀ L ∈ B, ∀ p q : ℝ², p ∈ L → q ∈ L → p ≠ q → L = line[ℝ, p, q] := by
    intro L hL p q hp hq hpq
    obtain ⟨⟨a, ha, b, hb, hab, hLab⟩, _⟩ := (hB L hL).1
    rw [← hLab] at hp hq ⊢
    exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq).symm
  let P : AffineSubspace ℝ ℝ² → ℝ² × ℝ² := fun L =>
    if h : L ∈ B then (Classical.choose (hpair L h),
      Classical.choose (Classical.choose_spec (hpair L h)).2)
    else (0, 0)
  have hP : ∀ L ∈ B, (P L).1 ∈ U ∧ (P L).2 ∈ U ∧ (P L).1 ∈ L ∧ (P L).2 ∈ L ∧
      (P L).1 0 < (P L).2 0 := by
    intro L hL
    simp only [P, dif_pos hL]
    have h1 := Classical.choose_spec (hpair L hL)
    have h2 := Classical.choose_spec h1.2
    exact ⟨h1.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩
  let g : AffineSubspace ℝ ℝ² → ℝ × ℝ := fun L => ((P L).1 0, (P L).2 0)
  have hg : Set.InjOn g (B : Set (AffineSubspace ℝ ℝ²)) := by
    intro L₁ h₁ L₂ h₂ he
    simp only [g, Prod.mk.injEq] at he
    obtain ⟨a1, b1, a1L, b1L, lt1⟩ := hP L₁ h₁
    obtain ⟨a2, b2, a2L, b2L, _⟩ := hP L₂ h₂
    have e1 : (P L₁).1 = (P L₂).1 := hinj (hUT a1) (hUT a2) he.1
    have e2 : (P L₁).2 = (P L₂).2 := hinj (hUT b1) (hUT b2) he.2
    have hne : (P L₁).1 ≠ (P L₁).2 := fun h => by rw [h] at lt1; exact lt_irrefl _ lt1
    rw [hline L₁ h₁ _ _ a1L b1L hne, hline L₂ h₂ _ _ a2L b2L (e1 ▸ e2 ▸ hne), e1, e2]
  let f := Function.invFunOn g (B : Set (AffineSubspace ℝ ℝ²))
  have hfB : ∀ e ∈ B.image g, f e ∈ B ∧ g (f e) = e := by
    intro e he
    have he' : e ∈ g '' (B : Set (AffineSubspace ℝ ℝ²)) := by
      simpa using he
    exact ⟨Function.invFunOn_mem he', Function.invFunOn_eq he'⟩
  refine ⟨B.image g, f, Finset.card_image_of_injOn hg, ?_, ?_⟩
  · intro e₁ h₁ e₂ h₂ he
    rw [← (hfB e₁ h₁).2, ← (hfB e₂ h₂).2, he]
  · intro e he
    obtain ⟨hm, hge⟩ := hfB e he
    obtain ⟨a1, b1, a1L, b1L, lt1⟩ := hP (f e) hm
    have h1 : (P (f e)).1 0 = e.1 := congrArg Prod.fst hge
    have h2 : (P (f e)).2 0 = e.2 := congrArg Prod.snd hge
    refine ⟨hm, ?_, ⟨_, a1, a1L, h1⟩, ⟨_, b1, b1L, h2⟩⟩
    rw [← h1, ← h2]
    exact lt1
