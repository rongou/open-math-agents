import OMAStatements.S_mo_347610

theorem OMA.solution : type_of% @OMA.S_mo_347610.main := by
  intro n
  calc
    2^(n - n/3) * (∑ k ∈ Finset.range (n/3+1), Nat.choose n k) =
        ∑ k ∈ Finset.range (n/3+1), 2^(n-n/3) * Nat.choose n k := Finset.mul_sum _ _ _
    _ ≤ ∑ k ∈ Finset.range (n/3+1), 2^(n-k) * Nat.choose n k := by
      apply Finset.sum_le_sum
      intro k hk
      have hkm : k ≤ n/3 := by simpa using (Finset.mem_range.mp hk)
      gcongr
      omega
    _ ≤ ∑ k ∈ Finset.range (n+1), 2^(n-k) * Nat.choose n k := by
      apply Finset.sum_le_sum_of_subset
      apply Finset.range_mono
      omega
    _ = 3^n := by simpa using (add_pow (1 : ℕ) 2 n).symm