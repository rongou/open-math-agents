import OMAStatements.S_oeis_a320487

/-!
Disproof of the conjecture in OEIS A320487 (that every start reaches 0 or 1).
Starting from 91 the map is periodic with period 5:
91 -> 182 -> 364 -> 728 -> 1456 -> 2912 -> 91 (delete the two 2's).
So every iterate of 91 lies in {91, 182, 364, 728, 1456}, which contains neither 0 nor 1.
This is the cycle found by Giovanni Resta (A323835, Feb 04 2019).
-/

open OMA.S_oeis_a320487 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a320487.main) := fun h => by
  obtain ⟨k, hk⟩ := h 91
  rw [← Nat.mod_add_div k 5, Function.iterate_add_apply,
    (Function.IsPeriodicPt.mul_const (show step^[5] 91 = 91 by decide +kernel) _).eq] at hk
  exact (by decide +kernel : ∀ r < 5, ¬(step^[r] 91 = 0 ∨ step^[r] 91 = 1)) _ (k.mod_lt (by decide)) hk
