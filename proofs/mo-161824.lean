import OMAStatements.S_mo_161824
import Mathlib

-- Proof against the statement in pull request 131640: Mathlib's IsHadamard.four_dvd_card.

theorem OMA.solution : type_of% @OMA.S_mo_161824.main := by
  intro n A hA hn
  have := hA.four_dvd_card (by simpa using hn)
  simpa using this
