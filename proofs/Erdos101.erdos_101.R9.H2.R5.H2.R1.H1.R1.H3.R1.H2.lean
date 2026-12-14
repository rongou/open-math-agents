import OMAReductions.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R1_H3_R1

/-! Removing edges that contain a forbidden pair. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R1_H3_R1.H2 := by
  classical
  intro α β W A D hunique
  let B := W.filter fun w => ∃ p ∈ D, p.1 ∈ A w ∧ p.2 ∈ A w
  have witness (w : β) (hw : w ∈ B) :
      ∃ p ∈ D, p.1 ∈ A w ∧ p.2 ∈ A w := (Finset.mem_filter.mp hw).2
  have hcard : B.card ≤ D.card := by
    let f (w : B) : D := ⟨(witness w w.property).choose, (witness w w.property).choose_spec.1⟩
    apply Finset.card_le_card_of_injective (f := f)
    intro a b he
    apply Subtype.ext
    by_contra hab
    have hp : (witness a a.property).choose = (witness b b.property).choose :=
      congrArg Subtype.val he
    have hpa := (witness a a.property).choose_spec
    have hpb := (witness b b.property).choose_spec
    rw [← hp] at hpb
    exact hunique _ hpa.1 a (Finset.mem_filter.mp a.property).1 b
      (Finset.mem_filter.mp b.property).1 hab ⟨hpa.2.1,hpa.2.2,hpb.2⟩
  refine ⟨W \ B, Finset.sdiff_subset, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (show B ⊆ W from Finset.filter_subset ..)]
    omega
  · intro w hw p hp h
    exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp hw).1,p,hp,h⟩)
