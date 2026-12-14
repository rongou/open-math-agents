import FormalConjectures.Wikipedia.RamanujanTau

open RamanujanTau PowerSeries WithPiTopology Finset

theorem OMA.solution : type_of% @RamanujanTau.τ_two := by
  obtain ⟨s, h⟩ := by simpa using ((continuous_coeff ℤ 1).tendsto _).comp multipliable.hasProd
  rw [τ, Δ, coeff_succ_X_mul 1, ← h (insert 1 s) (by simp), prod_pow, coeff_one_pow,
    ← mul_prod_erase _ _ (mem_insert_self 1 s), coeff_mul_prod_one_sub_of_lt_order]
  · simp
  · intro i hi
    rw [order_X_pow]
    exact_mod_cast (one_lt_of_ne_one (mem_erase.mp hi).1 : 1 < i)
