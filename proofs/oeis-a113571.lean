import OMAStatements.S_oeis_a113571

open OMA.S_oeis_a113571

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a113571.main) := by
  intro h
  have hm : 86021 ∈ firstAt 12 := by
    change 0 < (86021 : ℕ) ∧ 0 < (12 : ℕ) ∧ dividesPart 86021 12 ∧
      ∀ j : Fin 12, 0 < j.val → ¬ dividesPart 86021 j.val
    unfold dividesPart
    decide
  have hb := (h (11 : Fin 14)).2 hm
  change (86021 : ℕ) ≤ 6617 at hb
  omega
