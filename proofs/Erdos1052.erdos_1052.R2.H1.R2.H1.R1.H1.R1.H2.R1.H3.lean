import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H2.R1.H2.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H2.R1.H2.R1
-- p^e is odd, so 1 + p^e is even, and gcd(1 + p^e, p^e) = gcd(1, p^e) = 1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1_H2_R1.H3 := by
  intro p e hp hp2
  have h : Odd (p ^ e) := (hp.odd_of_ne_two hp2).pow
  exact ⟨h.one_add.two_dvd, by simp [Nat.Coprime]⟩
