import OMAStatements.S_mo_455942
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_455942.main := by
  intro k _ _ _
  rintro ⟨s, hs⟩
  have h : s 1 + s (-1) = 0 := by rw [← s.map_add]; simp
  have hc := congrArg Multiset.card h
  simp only [Multiset.card_add, Multiset.card_zero] at hc
  have hz : s 1 = 0 := Multiset.card_eq_zero.mp (by omega)
  have := hs 1
  rw [hz, Multiset.sum_zero] at this
  exact zero_ne_one this
