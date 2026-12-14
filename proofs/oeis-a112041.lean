import OMAStatements.S_oeis_a112041
import Mathlib

-- Shorter proof: @midnitefox.
theorem OMA.solution : type_of% @OMA.S_oeis_a112041.main := by
  rintro k ⟨h1, h3, h9, h27⟩ hk
  have e := @Nat.Prime.eq_one_or_self_of_dvd
  have := e h1 2
  have := e h1 5
  have := e h3 5
  have := e h9 5
  have := e h27 5
  grind
