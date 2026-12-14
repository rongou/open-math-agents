import OMAStatements.S_mo_217402
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_217402.main := fun R _ q n m f hq hn h => (hq.mul_left hn).isUnit_of_dvd' (by rw [h]; exact dvd_mul_left f m) dvd_rfl
