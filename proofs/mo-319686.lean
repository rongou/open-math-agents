import OMAStatements.S_mo_319686

theorem OMA.solution : type_of% @OMA.S_mo_319686.main := by
  intro S _ q hq hdvd hmem
  have h1 : q ∣ ∏ p ∈ S, p := Finset.dvd_prod_of_mem _ hmem
  have h2 : q ∣ 1 := (Nat.dvd_add_left h1).mp hdvd
  exact hq.not_dvd_one h2
