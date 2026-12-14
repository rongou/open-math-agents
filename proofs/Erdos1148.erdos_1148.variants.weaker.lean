import FormalConjectures.ErdosProblems.«1148»

/-! For input `n + 1`, choose `m = n.sqrt`. The remainder after `m ^ 2` is positive
and at most `2 * m + 1`. Its parity determines which consecutive squares to subtract. -/

theorem OMA.solution : type_of% @Erdos1148.erdos_1148.variants.weaker := by
  rintro (_ | n)
  · exact ⟨0, 0, 0, by simp⟩
  have hl := Nat.sqrt_le' n
  have hu := Nat.lt_succ_sqrt' n
  generalize n.sqrt = m at hl hu
  have h : m ^ 2 ≤ n + 1 := by omega
  have hm : (m : ℝ) ≤ √(n + 1 : ℕ) := Real.le_sqrt_of_sq_le (by exact_mod_cast h)
  rcases Nat.even_or_odd (n + 1 - m ^ 2) with ⟨j, hj⟩ | ⟨j, hj⟩ <;>
    have e := (Nat.sub_eq_iff_eq_add h).mp hj
  case' inl =>
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show j ≤ m by nlinarith)
    refine ⟨m + 1, k, k + 1, Nat.eq_sub_of_add_eq ?_, ?_, ?_, ?_⟩
  case' inr =>
    refine ⟨m, j + 1, j, Nat.eq_sub_of_add_eq ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | nlinarith
    | grw [← hm]
      norm_cast
      nlinarith
