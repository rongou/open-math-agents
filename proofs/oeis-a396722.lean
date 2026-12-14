import OMAStatements.S_oeis_a396722

open Polynomial Finset OMA.S_oeis_a396722 in
theorem OMA.solution : type_of% @OMA.S_oeis_a396722.main := by
  have hp : ∀ n : ℕ, p n = 1 - C (∏ i ∈ range n, (-((i : ℚ) + 1))⁻¹) *
      ∏ i ∈ range n, (X - C ((i : ℚ) + 2)) := by
    intro n
    unfold p
    symm
    apply Lagrange.eq_interpolate_of_eval_eq
    · intro i _ j _ h
      simpa using h
    · rw [card_range]
      refine lt_of_le_of_lt (degree_sub_le _ _) ?_
      refine max_lt ?_ ?_
      · rw [degree_one]; exact_mod_cast Nat.succ_pos n
      · refine lt_of_le_of_lt degree_le_natDegree ?_
        have h1 := natDegree_C_mul_le (∏ i ∈ range n, (-((i : ℚ) + 1))⁻¹)
          (∏ i ∈ range n, (X - C ((i : ℚ) + 2)))
        rw [natDegree_finsetProd_X_sub_C_eq_card, card_range] at h1
        exact_mod_cast Nat.lt_succ_of_le h1
    · intro i hi
      simp only [eval_sub, eval_one, eval_mul, eval_C, eval_prod, eval_X]
      split_ifs with h0
      · subst h0
        rw [← prod_mul_distrib, prod_eq_one, sub_self]
        intro k _
        have : ((k : ℚ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp
        ring
      · have hi' : i - 1 ∈ range n := by
          have := mem_range.mp hi
          exact mem_range.mpr (by omega)
        have hz : ((i : ℚ) + 1 - (((i - 1 : ℕ) : ℚ) + 2)) = 0 := by
          have : ((i - 1 : ℕ) : ℚ) = (i : ℚ) - 1 := by
            rw [Nat.cast_sub (by omega)]; simp
          rw [this]; ring
        rw [prod_eq_zero (f := fun k : ℕ => ((i : ℚ) + 1 - ((k : ℚ) + 2))) hi' hz, mul_zero, sub_zero]
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℚ, c = fun n => (∏ i ∈ range n, (-((i : ℚ) + 1))⁻¹) *
      ∏ i ∈ range n, ((5 / 2 : ℚ) - ((i : ℚ) + 2)) := ⟨_, rfl⟩
  have hcs : ∀ n : ℕ, c (n + 1) = c n * ((-((n : ℚ) + 1))⁻¹ * ((5 / 2 : ℚ) - ((n : ℚ) + 2))) := by
    intro n
    rw [hc]
    simp only [prod_range_succ]
    ring
  have ha : ∀ n : ℕ, a n = 4 ^ n / 2 * (1 - c n) := by
    intro n
    unfold a
    rw [hp, hc]
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_prod, eval_X]
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 from rfl, show m + 2 - 2 = m from rfl, ha, ha, ha, hcs (m + 1), hcs m]
  have h1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  have h2 : ((m : ℚ) + 1 + 1) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

