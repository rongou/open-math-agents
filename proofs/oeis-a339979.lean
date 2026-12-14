import OMAStatements.S_oeis_a339979
import Mathlib

-- Problem: A339979 coreful Zumkeller numbers.
-- 3375 = 3^3*5^3: coreful divisors sum to 6045 (odd) so no equal split, yet the proper ones split.
-- Both divisor sets are evaluated by the kernel.

open OMA.S_oeis_a339979 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a339979.main) := by
  intro h
  have e1 : corefulDivisors 3375 = {15, 45, 75, 135, 225, 375, 675, 1125, 3375} := by
    decide +kernel
  have e2 : properCorefulDivisors 3375 = {15, 45, 75, 135, 225, 375, 675, 1125} := by
    decide +kernel
  obtain ⟨a, b, -, -, hd, hc, he⟩ := (h.2 3375 (by norm_num)).mpr (by
    unfold IsCorefulHalfZumkeller
    rw [e2]
    exact ⟨{75, 135, 1125}, {15, 45, 225, 375, 675}, by decide, by decide, by decide, by decide,
      by decide⟩)
  have := Finset.sum_union hd (f := fun d : ℕ => d)
  rw [hc, e1] at this
  simp at this
  omega
