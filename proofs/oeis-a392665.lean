import OMAStatements.S_oeis_a392665

open OMA.S_oeis_a392665

private def rowNonneg (n : ℕ) := ∀ k, 1 ≤ k → k ≤ n → 0 ≤ T n k

private theorem borders (n : ℕ) (hn : 0 < n) : T n 1 = 1 ∧ T n n = 1 := by
  cases n <;> simp_all [T]

private theorem A392665.rowRecurrence (n k : ℕ) (a : 1 < k) (b : k < n+1) :
    T (n+1) k = (-4*((n : ℤ)+1)+4*k+1)*T n (k-1) + (-4*(k : ℤ)+5)*T n k := by
  simp [T, a, b, a.ne', b.ne]
  omega

-- At either edge the recurrence is the same affine map of the preceding edge.
private theorem edges (n : ℕ) (hn : 2 ≤ n) :
    T (n+1) 2 = 5-4*(n : ℤ)-3*T n 2 ∧
    T (n+1) n = 5-4*(n : ℤ)-3*T n (n-1) := by
  obtain ⟨left, right⟩ := borders n (by omega)
  constructor <;> rw [A392665.rowRecurrence _ _ (by omega) (by omega)]
  · rw [show (2 : ℕ) - 1 = 1 by decide, left]; ring
  · rw [right]; ring

-- Composing the edge map twice gives 9 times the old edge plus 8n - 14.
private theorem two_rows (n : ℕ) (hn : 2 ≤ n) (h : rowNonneg n) : rowNonneg (n+2) := by
  have middleNonpos (k : ℕ) (a : 1 < k) (b : k < n+1) : T (n+1) k ≤ 0 := by
    rw [A392665.rowRecurrence _ _ a b]
    refine add_nonpos ?_ ?_ <;> exact mul_nonpos_of_nonpos_of_nonneg (by omega) (h _ (by omega) (by omega))
  obtain ⟨l, r⟩ := edges n hn
  obtain ⟨l', r'⟩ := edges (n+1) (by omega)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at l' r'
  intro k a b
  have ends := borders (n+2) (by omega)
  rcases (show k=1 ∨ k=n+2 ∨ k=2 ∨ k=n+1 ∨ (2<k ∧ k≤n) by omega) with h1 | h2 | h3 | h4 | hk
  · simp [h1, ends.1]
  · simp [h2, ends.2]
  · rw [h3, l', l]
    have := h 2 (by omega) hn
    omega
  · rw [h4, r', r]
    have := h (n-1) (by omega) (by omega)
    omega
  · rw [A392665.rowRecurrence (n+1) k (by omega) (by omega)]
    refine add_nonneg ?_ ?_ <;> exact mul_nonneg_of_nonpos_of_nonpos (by omega) (middleNonpos _ (by omega) (by omega))

theorem OMA.solution : type_of% @OMA.S_oeis_a392665.main := by
  have rows (m : ℕ) : rowNonneg (2*m) := by
    induction m with
    | zero => intro k a b; omega
    | succ m ih =>
      cases m with
      | zero =>
        intro k a b
        obtain rfl | rfl : k=1 ∨ k=2 := by omega
        all_goals decide
      | succ m => rw [Nat.mul_succ]; exact two_rows _ (by omega) ih
  rintro n k ⟨m, rfl⟩
  simpa [two_mul] using rows m k

