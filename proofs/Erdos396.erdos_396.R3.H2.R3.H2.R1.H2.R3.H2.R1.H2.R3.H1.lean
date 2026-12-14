import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R1_H2_R3

/-!
# Prime exponents in a falling factorial

Each factor is positive, so its prime exponent contributes additively to the exponent in the product.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R1_H2_R3.H1 := by
  intro n k p hp hk
  have nonzero : ∀ i ∈ Finset.range (k + 1), n - i ≠ 0 := by
    intro i hi
    have hi_le : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact (Nat.sub_pos_of_lt (hi_le.trans_lt hk)).ne'
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply nonzero]
  exact Finset.sum_congr rfl fun i _ => Nat.factorization_def (n - i) hp

