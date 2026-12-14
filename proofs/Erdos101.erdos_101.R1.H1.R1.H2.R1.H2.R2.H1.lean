import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R2

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H2.R2
-- Credit: @t1c1
/-! Splitting by equality of second coordinates gives two classes. One has enough pairs for the requested subset. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R2.H1 := by
  classical
  intro m₁ m₂ W h
  let P := fun v : _ × _ => (v.1 : EuclideanSpace ℝ (Fin 2)) 1 = (v.2 : EuclideanSpace ℝ (Fin 2)) 1
  have select (Q : _ → Prop) [DecidablePred Q] (m : ℕ) (hm : m ≤ (W.filter Q).card) :
      ∃ A ⊆ W, A.card = m ∧ ∀ v ∈ A, Q v := by
    obtain ⟨A, sub, card⟩ := Finset.exists_subset_card_eq hm
    exact ⟨A, sub.trans (Finset.filter_subset _ _), card, fun v hv => (Finset.mem_filter.mp (sub hv)).2⟩
  have count := Finset.card_filter_add_card_filter_not (s := W) P
  by_cases enough : m₁ ≤ (W.filter P).card
  · exact Or.inl (select P m₁ enough)
  · exact Or.inr (select (fun v => ¬ P v) m₂ (by omega))
