import OMAStatements.S_mo_456080
import Mathlib

-- Problem: mo-456080
-- Upstream: https://mathoverflow.net/questions/456080
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_456080

theorem OMA.solution : type_of% @OMA.S_mo_456080.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · repeat' first | apply And.intro | intro
    all_goals simp [diff, cup, cup1, cAdd, cSub, cSgn, cZero, cOne]
    all_goals repeat' apply And.intro
    all_goals ring
  · intro h
    have he := h e0 e01 0 1 (.inl ⟨rfl, rfl⟩) (.inr ⟨rfl, rfl, rfl⟩)
    norm_num [cup, e0, e01, cSmul, koszulSign] at he
  · norm_num [cup, e0, e01]
  · rintro x y dx dy (⟨rfl, hx⟩ | ⟨rfl, hx, hx'⟩) (⟨rfl, hy⟩ | ⟨rfl, hy, hy'⟩)
    all_goals simp_all [symCup, cSmul, koszulSign, cAdd, cup, add_comm]
  · intro x y
    simp [diff, symCup, cSmul, cAdd, cup, cSgn]
    ring
  · intro x y
    simp [diff, symCup, cSmul, cAdd, cup, cup1, cSgn, cSub]
    constructor <;> try constructor
    all_goals ring
  · norm_num [symCup, cup, e0, e01, cSmul, cAdd]
  · intro x y z
    simp [m3, diff, symCup, cSmul, cAdd, cup, cSgn, cSub]
    repeat' apply And.intro
    all_goals ring
  · rintro x y z dx dy dz (⟨rfl, hx⟩ | ⟨rfl, hx, hx'⟩)
      (⟨rfl, hy⟩ | ⟨rfl, hy, hy'⟩) (⟨rfl, hz⟩ | ⟨rfl, hz, hz'⟩)
    all_goals simp_all [m3, cAdd, cSmul, koszulSign, cZero]
    all_goals constructor <;> ring
  · repeat' first | apply And.intro | intro
    all_goals simp [diff, sdrI, sdrP, sdrH, cOne, cZero, cup, symCup, cSmul, cAdd, cSub]
    all_goals repeat' apply And.intro
    all_goals ring
