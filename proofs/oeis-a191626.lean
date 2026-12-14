import OMAStatements.S_oeis_a191626

open OMA.S_oeis_a191626

theorem OMA.solution : type_of% @OMA.S_oeis_a191626.main := by
  intro dickson
  have infinite := dickson 4 ![6, 6, 36, 36] ![-1, 1, -1, 1] (by decide) (by decide) (by
    intro p hp
    have h : ¬ (p : ℤ) ∣ 1 := by exact_mod_cast hp.not_dvd_one
    refine ⟨0, fun i => ?_⟩
    fin_cases i <;> simp [h])
  refine Set.infinite_of_injOn_mapsTo Int.ofNat_injective.injOn ?_ infinite
  intro n hn
  change IsTerm (n : ℤ)
  unfold IsTerm
  simp only [sub_eq_add_neg]
  exact ⟨hn 0, hn 1, hn 2, hn 3⟩
