import OMAStatements.S_oeis_a006186
import Mathlib

open OMA.S_oeis_a006186 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a006186.main) := fun h => by
  ring_nf at h
  have E : ∀ n ∈ Finset.range 17, _ := fun n _ => congrArg (coeff n) h
  simp [sub_mul, add_mul, mul_assoc, ← map_ofNat (C : ℤ →+* _), -eq_intCast, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_X, coeff_one, Finset.range_add_one] at E
  linarith [Int.natCast_nonneg (a006186 20)]

