import OMAStatements.S_mo_124919
import Mathlib

open EuclideanGeometry

theorem OMA.solution : type_of% @OMA.S_mo_124919.main := by
  intro V _ _ _ A B C h
  have key : ∀ x y z : V, ({x, y, z} : Set V) = {A, B, C} → ¬ Collinear ℝ ({x, y, z} : Set V) :=
    fun x y z hs => by rwa [hs]
  have e1 := angle_le_iff_dist_le (key C A B (by grind))
  have e2 := angle_le_iff_dist_le (key B A C (by grind))
  have e3 := angle_le_iff_dist_le (key C B A (by grind))
  have e4 := angle_le_iff_dist_le (key B C A (by grind))
  rw [angle_comm C B A, angle_comm C A B, dist_comm C A, dist_comm C B] at e1
  rw [angle_comm B C A, dist_comm B A] at e2
  rw [angle_comm C A B, angle_comm C B A, dist_comm C B, dist_comm C A] at e3
  rw [angle_comm B C A, dist_comm B A] at e4
  exact ⟨fun hh => ⟨e1.mp hh.1, e2.mp hh.2⟩, fun hh => ⟨e3.mp hh.1, e4.mp hh.2⟩⟩
