import OMAStatements.S_oeis_a131649

open OMA.S_oeis_a131649 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a131649.main := by
  let F : PowerSeries ℤ := PowerSeries.mk (fun k => a (k+3))
  change F * (X - 1)^3 = _
  have hL : F * (X - 1)^3 =
      F * X^3 - C 3 * (F * X^2) + C 3 * (F * X^1) - F := by
    simp
    ring
  have hR : (4 * (X - 1)^3 + 2 * X * ((X - 2)^2 * X - 4) : PowerSeries ℤ) =
      C 2 * X^4 - C 4 * X^3 - C 4 * X^2 +
      C 4 * X^1 - C 4 := by
    simp
    ring
  rw [hL, hR]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_C, coeff_mul_X_pow', coeff_X_pow,
    coeff_one, F, coeff_mk]
  rcases n with _ | _ | _ | _ | _ | n
  all_goals norm_num [a]
  all_goals simp (disch := omega) [a, Nat.cast_add] <;> ring
