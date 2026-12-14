import OMAReductions.R_wp_no_three_in_line_problem_R1

theorem OMA.solution : OMA.R_wp_no_three_in_line_problem_R1.H1 := by
  intro n S hS
  have fiber_le_two : ∀ (f : Fin n × Fin n → Fin n),
      (∀ p q r : Fin n × Fin n, f p = f q → f p = f r →
        OMA.S_wp_no_three_in_line_problem.Collinear3 p q r) →
      ∀ i : Fin n, (S.filter (fun p => f p = i)).card ≤ 2 := by
    intro f hf i
    by_contra h
    rw [not_le] at h
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 h
    simp only [Finset.mem_filter] at ha hb hc
    exact hS a ha.1 b hb.1 c hc.1 hab hac hbc
      (hf a b c (ha.2.trans hb.2.symm) (ha.2.trans hc.2.symm))
  refine ⟨fiber_le_two Prod.fst ?_, fiber_le_two Prod.snd ?_⟩ <;>
    (intro p q r h1 h2
     unfold OMA.S_wp_no_three_in_line_problem.Collinear3
     rw [← h1, ← h2]
     ring)