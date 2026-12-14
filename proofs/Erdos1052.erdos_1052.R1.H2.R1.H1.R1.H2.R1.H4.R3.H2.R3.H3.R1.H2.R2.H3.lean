import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R2.H1.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R2.H1.R2
-- Credit: @lennyRug
-- H3 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ n.Prime

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H2_R2.H3 := by
  intro n hn hp
  obtain ⟨hs, _⟩ := hn
  have hsub : Erdos1052.properUnitaryDivisors n ⊆ {1} := by
    intro d hd
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico] at hd
    rcases (Nat.dvd_prime hp).1 hd.2.1 with h | h
    · simp [h]
    · omega
  have h1 := Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) hsub
  simp only [Finset.sum_singleton] at h1
  have h2 := hp.two_le
  omega
