import OMAStatements.S_mse_4361332
import Mathlib

/-!
An allocation costs at most x precisely when it assigns each pile at least
the ceiling of its size divided by x. Using this equivalence in both
directions identifies the least feasible cost with the left endpoint.
-/

open OMA.S_mse_4361332 Finset

theorem OMA.solution : type_of% @OMA.S_mse_4361332.main := by
  intro n h p hp hh
  have hfin : (costs p h).Finite :=
    (Set.finite_range (cost p : (Fin (n + 1) → Fin (h + 1)) → ℝ)).subset
      (by rintro _ ⟨q, -, -, rfl⟩; exact ⟨q, rfl⟩)
  let ones : Fin (n + 1) → Fin (h + 1) := fun _ => ⟨1, by omega⟩
  have hne : (costs p h).Nonempty := ⟨_, ones, by simp [ones], by simpa [ones], rfl⟩
  obtain ⟨t, ht⟩ := hfin.isCompact.exists_isLeast hne
  obtain ⟨q, hq, hsum, rfl⟩ := ht.1
  refine ⟨_, ht, ?_, ?_⟩
  · exact (div_pos (hp 0) (Nat.cast_pos.mpr (hq 0))).trans_le
      (le_sup' (fun i => p i / ((q i).val : ℝ)) (mem_univ 0))
  intro x hx
  have hcost (r : Fin (n + 1) → Fin (h + 1)) (hr : ∀ i, 0 < (r i).val) :
      cost p r ≤ x ↔ ∀ i, ⌈p i / x⌉₊ ≤ (r i).val := by
    simp only [cost, sup'_le_iff, mem_univ, true_implies, Nat.ceil_le]
    exact forall_congr' fun i => div_le_comm₀ (Nat.cast_pos.mpr (hr i)) hx
  constructor
  · intro hbudget
    let a i := ⌈p i / x⌉₊
    have ha i : a i ≤ h :=
      (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hbudget
    let r i : Fin (h + 1) := ⟨a i, Nat.lt_succ_of_le (ha i)⟩
    have hr i : 0 < (r i).val := Nat.ceil_pos.mpr (div_pos (hp i) hx)
    exact (ht.2 ⟨r, hr, hbudget, rfl⟩).trans ((hcost r hr).2 fun _ => le_rfl)
  · intro ht'
    exact (sum_le_sum fun i _ => (hcost q hq).1 ht' i).trans hsum
