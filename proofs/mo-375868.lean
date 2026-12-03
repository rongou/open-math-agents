import OMAStatements.S_mo_375868
import Mathlib

/-!
# Permutations with an odd number of good alternating sets, `n ≤ 5`

A finite computation: for each permutation of `Fin n`, `n ≤ 5`, the good sets are counted among
the `2^n` subsets, and the kernel evaluates the five counts.
-/

theorem OMA.solution : type_of% @OMA.S_mo_375868.main := by
  decide +kernel
