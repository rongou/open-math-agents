import OMAStatements.S_oeis_a088734
import Mathlib

open OMA.S_oeis_a088734

/-- 29 = 5^5 - 2*1548 is the first prime in the list p^p - 2*1548, since 2^2 and 3^3 are
below 2*1548. Every prime below 3125 arises this way for p = 5, so the conjecture fails. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a088734.main) := by
  intro h
  have ht : IsTerm 29 := by
    refine ⟨1548, 5, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try norm_num
    intro q hq hprime hlt
    interval_cases q
    all_goals first | (norm_num at hlt) | (norm_num at hprime)
  have := h 29 ht (by norm_num)
  revert this
  decide
