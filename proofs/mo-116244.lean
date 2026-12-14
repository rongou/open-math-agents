import OMAStatements.S_mo_116244
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_116244.main := by
  intro k hk
  refine ⟨(-1) ^ (k + 1) * 2 ^ (2 * k - 1) * bernoulli (2 * k) / (2 * k).factorial, ?_⟩
  convert hasSum_zeta_nat (k := k) (by omega) using 1
  push_cast
  ring
