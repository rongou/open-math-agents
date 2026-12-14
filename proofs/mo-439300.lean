import OMAStatements.S_mo_439300
open Finset

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_439300.main := by
  intro n m ι _ _ χY χ mult hdecomp horth k
  unfold OMA.S_mo_439300.charInnerProduct
  rw [show (∑ x : Equiv.Perm (Fin n), χY (OMA.S_mo_439300.blockPerm x) * star (χ k x)) =
      ∑ x : Equiv.Perm (Fin n), (∑ a : ι, mult a * χ a x) * star (χ k x) by
        apply sum_congr rfl
        intro x hx
        rw [hdecomp x]]
  simp_rw [sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc, ← mul_sum]
  rw [mul_sum]
  trans ∑ a : ι, mult a * OMA.S_mo_439300.charInnerProduct (χ a) (χ k)
  · simp [horth]
  · apply sum_congr rfl
    intro a ha
    unfold OMA.S_mo_439300.charInnerProduct
    ring
