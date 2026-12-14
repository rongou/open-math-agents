import OMAStatements.S_oeis_a389474
import Mathlib

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a389474.main := by
  intro A h0 h1 h n hn
  generalize hBdef : X ^ 2 + 2 * X ^ 3 + 2 * A ^ 2 = B at h
  have hB0 : constantCoeff B = 0 := by simp [← hBdef, h0]
  have hsB : HasSubst B := HasSubst.of_constantCoeff_zero' hB0
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : PowerSeries ℤ, A = X + X ^ 2 * A₂ := by
    refine ⟨mk fun k => coeff (k + 2) A, ?_⟩
    ext k
    rw [map_add, coeff_X_pow_mul', coeff_X]
    rcases k with _ | _ | k
    · simp [h0]
    · simp [h1]
    · simp
  nth_rw 1 [hA₂] at h
  rw [subst_add hsB, subst_mul hsB, subst_pow hsB, subst_X hsB] at h
  generalize (subst B A₂ : PowerSeries ℤ) = Q at h
  have hmod : ∀ k, (3 : ℤ) ∣ coeff k B := by
    have e1 := congrArg (map (Int.castRingHom (ZMod 3))) (by linear_combination (-3) * hBdef - 2 * h :
      B = 3 * (X ^ 2 + 2 * X ^ 3) + 2 * B ^ 2 * Q)
    simp only [map_add, map_mul, map_pow, map_ofNat] at e1
    rw [← map_ofNat C 3, show (3 : ZMod 3) = 0 from rfl, map_zero, zero_mul, zero_add] at e1
    have hc : constantCoeff (map (Int.castRingHom (ZMod 3)) B) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hB0,
        map_zero]
    have e3 := (IsUnit.mul_left_eq_zero (isUnit_iff_constantCoeff.2 (by simp [hc]) :
      IsUnit (1 - 2 * map (Int.castRingHom (ZMod 3)) B * map (Int.castRingHom (ZMod 3)) Q))).1
      (by linear_combination e1)
    intro k
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (coeff k B) 3).1
      (by simpa using congrArg (coeff k) e3)
  obtain ⟨B', hB'⟩ : ∃ B' : PowerSeries ℤ, B = C (3 : ℤ) * B' := by
    refine ⟨mk fun k => coeff k B / 3, ?_⟩
    ext k
    rw [coeff_C_mul, coeff_mk, Int.mul_ediv_cancel' (hmod k)]
  rw [show A ^ 2 = X ^ 2 + X ^ 3 + X ^ 3 + B ^ 2 * Q by linear_combination (-1) * hBdef - h, hB',
    mul_pow, ← map_pow, mul_assoc, map_add, coeff_C_mul]
  simp [coeff_X_pow, show n ≠ 2 by omega, show n ≠ 3 by omega]
