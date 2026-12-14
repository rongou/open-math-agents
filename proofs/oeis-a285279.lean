import OMAStatements.S_oeis_a285279
open OMA.S_oeis_a285279
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285279.main) := fun h => by
  have e := (h 4 (by norm_num)).2
  have u := Nat.nth_count (p := fun i => 1 ≤ i ∧ A285277 i = 1) (n := 6) (by decide +kernel)
  rw [show Nat.count (fun i => 1 ≤ i ∧ A285277 i = 1) 6 = 3 by decide +kernel] at u
  rw [show a 4 = 6 from u] at e
  push_cast at e
  nlinarith [Real.sq_sqrt (zero_le_two (α := ℝ)), Real.sqrt_nonneg 2]
