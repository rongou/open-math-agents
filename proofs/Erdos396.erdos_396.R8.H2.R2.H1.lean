import OMAReductions.R_Erdos396_erdos_396_R8_H2_R2

/- Kummer's theorem for `C(2n, n) = C(2n, n)`: Mathlib's `Nat.factorization_choose` with the bound
`b = log p (2n) + 1`, after rewriting `2n - n = n`. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R8_H2_R2.H1 := by
  intro p n hp
  rw [Nat.centralBinom_eq_two_mul_choose,
    Nat.factorization_choose hp (by omega : n ≤ 2 * n) (Nat.lt_succ_self _)]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, Nat.lt_succ_iff,
    two_mul, Nat.add_sub_cancel]

-- re-run check now that the split has merged
