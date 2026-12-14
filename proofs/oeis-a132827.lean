import OMAStatements.S_oeis_a132827

open OMA.S_oeis_a132827 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a132827.main) := by
  intro h
  have h40 := h 4 0
  change a 14 = start 4 at h40
  have ha : a 14 = 6 := by
    have hroot : Nat.sqrt (8 * 14 + 1) = 10 := by
      rw [show 8 * 14 + 1 = 10 * 10 + 13 by decide]
      exact Nat.sqrt_add_eq 10 (by decide)
    simp only [a, hroot]
    decide
  have hs : start 4 = 6 := h40.symm.trans ha
  have hf : f 2 = 6 := by
    unfold f
    have lo : (2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    have hi : Real.sqrt 5 < (3 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    rw [Nat.floor_eq_iff (by positivity)]
    norm_num
    constructor <;> linarith
  have hm := Nat.nth_mem_of_ne_zero (p := fun m => 0 < m ∧ ¬ ∃ n, 0 < n ∧ f n = m)
    (n := 4) (show start 4 ≠ 0 by omega)
  change 0 < start 4 ∧ ¬ ∃ n, 0 < n ∧ f n = start 4 at hm
  exact hm.2 ⟨2, by decide, hf.trans hs.symm⟩
