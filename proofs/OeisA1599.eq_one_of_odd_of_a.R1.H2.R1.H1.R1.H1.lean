import OMAReductions.R_OeisA1599_eq_one_of_odd_of_a_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_OeisA1599_eq_one_of_odd_of_a_R1_H2_R1_H1_R1.H1 := by
  rintro exclude n hn ho hnp _ ⟨m, rfl⟩
  have hm : Odd m := (Nat.odd_mul.mp ho).1
  have hmp : ¬ IsPrimePow m := fun h ↦
    hnp (by simpa only [pow_two] using h.pow (k := 2) (by decide))
  by_cases hlarge : 15 ≤ m
  · exact (exclude m hlarge hm hmp (by simpa only [pow_two] using hn.2)).elim
  · obtain ⟨k, rfl⟩ := hm
    have hk : k ≤ 6 := by omega
    interval_cases k <;> first
      | rfl
      | exact (hmp ((isPrimePow_nat_iff _).2 ⟨3, 2, by decide, by decide, rfl⟩)).elim
      | exact (hmp (Nat.Prime.isPrimePow (by norm_num))).elim
