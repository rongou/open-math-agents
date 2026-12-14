import OMAStatements.S_mo_73966

open Matrix

-- Per permutation: write the squared product as a product over i of f (p i) * f i, then compare factor by factor.
theorem OMA.solution : type_of% @OMA.S_mo_73966.main := by
  intro n w y s _ J
  rw [det_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  nth_rw 1 [sq (∏ i, _), ← Equiv.prod_comp p fun i => if p i = i then 1 else y i, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : p i = i <;> simp [J, hi] <;> ring


