import OMAStatements.S_mo_226848
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_226848.main := by
  refine ⟨fun x y z _ _ _ h => ?_, fun y z => ⟨1 - y * z, by ring⟩⟩
  have h2 : ((Int.gcd (x + y) z : ℕ) : ℤ) ∣ z := Int.gcd_dvd_right ..
  have := dvd_add ((dvd_add (Int.gcd_dvd_left ..) h2).trans h) (h2.mul_left (x * y))
  exact Nat.dvd_one.mp (by exact_mod_cast (by simpa using this : ((Int.gcd (x + y) z : ℕ) : ℤ) ∣ 1))
