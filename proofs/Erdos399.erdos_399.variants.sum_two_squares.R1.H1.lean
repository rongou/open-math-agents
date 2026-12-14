import OMAReductions.R_Erdos399_erdos_399_variants_sum_two_squares_R1

theorem OMA.solution : OMA.R_Erdos399_erdos_399_variants_sum_two_squares_R1.H1 := by
  intro n hn hmax
  have : ∀ k : Fin 101, 7 ≤ k.1 →
      ∃ q : Fin 101, q.1.Prime ∧ q.1 % 4 = 3 ∧ k.1 < 2 * q.1 ∧ q.1 ≤ k.1 := by
    decide +kernel
  obtain ⟨q, hq⟩ := this ⟨n, by omega⟩ hn
  exact ⟨_, hq⟩
