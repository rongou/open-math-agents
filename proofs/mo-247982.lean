import OMAStatements.S_mo_247982

open OMA.S_mo_247982

theorem OMA.solution : type_of% @OMA.S_mo_247982.main := by
  intro p hp
  dsimp only
  by_cases h2 : p = 2
  · subst h2
    rw [if_pos rfl]
    refine ⟨⟨⟨by norm_num, 3, by norm_num, by norm_num, by norm_num⟩, ?_⟩,
      3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    rintro k ⟨hk, d, hd1, hd2, hdvd⟩
    by_contra hlt
    push_neg at hlt
    interval_cases k
    · norm_num at hd2 hdvd
      interval_cases d
      norm_num at hdvd
    · norm_num at hd2 hdvd
      interval_cases d <;> norm_num at hdvd
  · rw [if_neg h2]
    have h3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have hodd : Odd p := hp.odd_of_ne_two h2
    have h2d : 2 ∣ p ^ 1 + 1 := by
      rw [pow_one]
      exact (Odd.add_one hodd).two_dvd
    refine ⟨⟨⟨by norm_num, 2, by norm_num, by rw [pow_one]; omega, h2d⟩, ?_⟩,
      2, by norm_num, by norm_num, by rw [pow_one]; omega, h2d⟩
    rintro k ⟨hk, -⟩
    exact hk
