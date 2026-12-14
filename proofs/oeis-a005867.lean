import OMAStatements.S_oeis_a005867

open OMA.S_oeis_a005867 PowerSeries

/-- At n = 0, the first two coefficients of the proposed numerator are 1 and 0. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a005867.main) := by
  intro h
  obtain ⟨P, _, hsym, hp⟩ := h 0
  have first : Nat.nth (fun m => 0 < m) 0 = 1 := by
    simpa [Nat.count_succ] using Nat.nth_count (p := fun m => 0 < m) (n := 1) (by decide)
  have second : Nat.nth (fun m => 0 < m) 1 = 2 := by
    simpa [Nat.count_succ] using Nat.nth_count (p := fun m => 0 < m) (n := 2) (by decide)
  have eq := hsym 0 (by simp [period])
  simp only [period, Finset.range_zero, Finset.prod_empty, Nat.sub_zero] at eq
  rw [← Polynomial.coeff_coe, ← Polynomial.coeff_coe, ← hp] at eq
  have pairs : Finset.antidiagonal 1 = {((0, 1) : ℕ × ℕ), (1, 0)} := by decide
  norm_num [period, coeff_mul, pairs, coeff_X,
    roughSeries, primePrefix, first, second] at eq
