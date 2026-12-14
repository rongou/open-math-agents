import OMAStatements.S_mse_2347403
open Finset

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mse_2347403.main := by
  intro q hq _
  refine ⟨q 0 + q 1, fun k hk => ?_⟩
  have hk2 : 2 ≤ k := by
    by_contra! h
    have h' := hq.monotone (show k ≤ 1 by omega)
    omega
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = 2 + j := ⟨k - 2, by omega⟩
  have htail :
      (∑ i ∈ range j, q (2 + i)) ≤ j * q (2 + j) := by
    calc
      _ ≤ ∑ _i ∈ range j, q (2 + j) := by
        exact sum_le_sum fun i hi =>
          (hq (Nat.add_lt_add_left (mem_range.mp hi) 2)).le
      _ = _ := by simp
  have hcount : 2 + j - 1 = j + 1 := by omega
  calc
    _ ≤ ∑ i ∈ range (2 + j), q i := by
      rw [sum_filter]
      exact sum_le_sum fun i _ => by split <;> simp
    _ = q 0 + q 1 + ∑ i ∈ range j, q (2 + i) := by
      rw [sum_range_add]
      simp [sum_range_succ]
    _ ≤ q (2 + j) + j * q (2 + j) := Nat.add_le_add hk.le htail
    _ = (2 + j - 1) * q (2 + j) := by
      rw [hcount, Nat.add_mul]
      simp [Nat.add_comm]
