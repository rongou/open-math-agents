import OMAStatements.S_mo_357167
import Mathlib

-- Credit: @pankajarm
theorem OMA.solution : type_of% @OMA.S_mo_357167.main := by
  intro R _ d A hdd hL
  have key : ∀ x : R, d (d x + A * x) + A * (d x + A * x) = (d A + A * A) * x := by
    intro x
    rw [map_add, hdd, hL]
    noncomm_ring
  refine ⟨key, ?_, ?_⟩
  · intro h
    have := h 1
    simp only at this
    rw [key, mul_one] at this
    exact this
  · intro h x
    simp only
    rw [key, h, zero_mul]
