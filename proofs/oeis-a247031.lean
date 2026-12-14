import OMAStatements.S_oeis_a247031
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a247031.main := by
  rintro A B rfl n
  have h := MvPowerSeries.map_frobenius_expand (R := ZMod 3) (σ := Unit) 3 three_ne_zero (f := map (Int.castRingHom (ZMod 3)) B)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id, RingHom.id_apply] at h
  have e : expand 3 three_ne_zero (map (Int.castRingHom (ZMod 3)) B) = _ := h
  have := congrArg (coeff (3*n)) e
  rw [coeff_expand_mul, ← map_pow, coeff_map, coeff_map] at this
  have k := (ZMod.intCast_eq_intCast_iff (coeff (3 * n) (B ^ 3)) 2 3).symm
  have l := (ZMod.intCast_eq_intCast_iff (coeff n B) 2 3).symm
  push_cast at k l
  rw [k, l, ← eq_intCast (Int.castRingHom _), ← this]; rfl
