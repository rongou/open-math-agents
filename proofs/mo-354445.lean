import OMAStatements.S_mo_354445
open Finset

theorem OMA.solution : type_of% @OMA.S_mo_354445.main := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : Icc 1 n = insert 1 (Icc 2 n) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have h2 : (1 : ℕ) ∉ Icc 2 n := by simp
    rw [h1, sum_powerset_insert h2, ← sum_add_distrib]
    apply sum_eq_zero
    intro t ht
    have h3 : (1 : ℕ) ∉ t := fun h => h2 (mem_powerset.1 ht h)
    rw [card_insert_of_notMem h3, prod_insert h3, one_mul, pow_succ]
    ring
