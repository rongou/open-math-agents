import OMAStatements.S_oeis_a197170

namespace OMA

/-- A squarefree natural number is not divisible by `4`. -/
lemma a197170_not_four_dvd {k : ℕ} (hk : Squarefree k) : ¬ 4 ∣ k := by
  intro h4
  have hu : 2 = 1 := Nat.isUnit_iff.mp (hk 2 h4)
  omega

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a197170.main) := by
  intro h
  obtain ⟨k, x, y, _, hsq, _, hg⟩ := h 4 (by norm_num)
  apply OMA.a197170_not_four_dvd hsq
  rw [← hg]
  exact Nat.gcd_dvd_left _ _

