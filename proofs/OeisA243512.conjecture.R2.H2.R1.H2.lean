import OMAReductions.R_OeisA243512_conjecture_R2_H2_R1

open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_OeisA243512_conjecture_R2_H2_R1.H2 := by
  intro n hlin m p e hm hp hpm he heq
  by_cases he1 : e = 1
  · subst e
    right
    by_contra hdiv
    have hcp : p.Coprime (ArithmeticFunction.sigma 1 m) :=
      hp.coprime_iff_not_dvd.mpr hdiv
    dsimp only at heq
    rw [pow_one, hcp] at heq
    apply hlin m p hm hp hpm hdiv
    simpa [Finset.sum_range_succ, Nat.add_comm] using heq
  · left
    omega
