import OMAStatements.S_oeis_a259569

/-!
# A259569: Gomez's row-polynomial identity
By recursion on `n`, `T n k = C(n+1, k+2) * (2^(k+2) - 2)` for `k < n`; then expand both binomial
powers with `add_pow`, peel off the first two terms and compare the remaining sums.
-/

open OMA.S_oeis_a259569 Polynomial

theorem tf : ∀ n k, k < n → T n k = (n+1).choose (k+2) * (2^(k+2)-2)
  | n+1, k, hk => by
      rw [T]; split_ifs <;> try omega
      · simp [*]
      · rw [tf n k ‹_›, show n-k = n+1+1-(k+2) by omega]
        exact Nat.div_eq_of_eq_mul_left (by omega) (by linear_combination (2^(k+2)-2) * Nat.choose_mul_succ_eq (n+1) (k+2))

theorem OMA.solution : type_of% @OMA.S_oeis_a259569.main := by
  intro n
  rw [Finset.sum_congr rfl fun k hk => by rw [tf n k (Finset.mem_range.1 hk)]]
  simp [Nat.cast_sub, Nat.le_self_pow, add_comm X, add_pow, Finset.sum_range_succ', Nat.sub_sub]
  ring_nf
  simp [Finset.sum_add_distrib, Finset.mul_sum, mul_comm]
