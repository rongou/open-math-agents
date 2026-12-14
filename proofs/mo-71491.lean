import OMAStatements.S_mo_71491
import Mathlib

-- Gerhard Paseman also noted the n = 2 exception in the source discussion.
-- https://mathoverflow.net/questions/71491#comment181067_71491
-- For n = 2 the only positive split is 1 + 1, and 1 ≡ 4 modulo 3.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_71491.main) := by
  intro h
  obtain ⟨a, b, ha, hb, hab, hne⟩ := h 2 le_rfl 3 (by decide)
  obtain rfl : a = 1 := by omega
  obtain rfl : b = 1 := by omega
  exact hne (by decide)
