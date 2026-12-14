import OMAStatements.S_mo_15346

open OMA.S_mo_15346 Finset

private theorem weights (f : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ range m, ∑ k ∈ range (i+1), f k) =
    ∑ k ∈ range m, ((m-k : ℕ) : ℝ) * f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ = (∑ k ∈ range m, ((m-k : ℕ) : ℝ) * f k) +
            ((∑ k ∈ range m, f k) + f m) := by
        rw [sum_range_succ, ih, sum_range_succ f m]
      _ = (∑ k ∈ range m, ((m+1-k : ℕ) : ℝ) * f k) + f m := by
        rw [← add_assoc, ← sum_add_distrib]
        congr 1
        apply sum_congr rfl
        intro k hk
        have hk' := mem_range.1 hk
        rw [show m+1-k = (m-k)+1 by omega,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      _ = _ := by
        rw [sum_range_succ]
        simp

theorem OMA.solution : type_of% @OMA.S_mo_15346.main := by
  intro n m y
  exact weights (fun k => binomialMass n k y) m