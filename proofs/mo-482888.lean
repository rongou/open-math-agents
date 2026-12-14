import OMAStatements.S_mo_482888

open OMA.S_mo_482888

open Polynomial

namespace OMA.P_mo_482888

theorem small (α : ℂ) :
    resultant (C (3 * α) * X ^ 2 - C α) (C 5 * X ^ 3 + C (10 * α)) 2 3
      = -25 * α ^ 3 * (1 - 108 * α ^ 2) := by
  have hM : sylvester (C (3 * α) * X ^ 2 - C α) (C 5 * X ^ 3 + C (10 * α)) 2 3 =
      !![10 * α, 0, -α, 0, 0;
         0, 10 * α, 0, -α, 0;
         0, 0, 3 * α, 0, -α;
         5, 0, 0, 3 * α, 0;
         0, 5, 0, 0, 3 * α] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sylvester, Fin.addCases, coeff_C, coeff_X_pow, Fin.cast, mul_assoc, coeff_C_mul]
  rw [resultant, hM]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

end OMA.P_mo_482888

theorem OMA.solution : type_of% @OMA.S_mo_482888.main := by
  intro α
  set f : ℂ[X] := X ^ 5 + C (5 * α) * X ^ 2 - C α with hf
  set g : ℂ[X] := C 5 * X ^ 3 + C (10 * α) with hg
  set r : ℂ[X] := C (3 * α) * X ^ 2 - C α with hr
  set p : ℂ[X] := C (1 / 5) * X ^ 2 with hp
  have hnd : f.natDegree = 5 := by rw [hf]; compute_degree!
  have hlc : f.leadingCoeff = 1 := by
    rw [leadingCoeff, hnd, hf]; simp [coeff_X_pow, coeff_C, mul_assoc, coeff_C_mul]
  have hdeg : 0 < f.degree := natDegree_pos_iff_degree_pos.mp (by rw [hnd]; norm_num)
  have hg3 : g.natDegree = 3 := by rw [hg]; compute_degree!
  have hder : derivative f = X * g := by
    rw [hf, hg]
    simp [derivative_mul]
    have e4 : (C 4 : ℂ[X]) = 4 := map_ofNat C 4
    have e5 : (C 5 : ℂ[X]) = 5 := map_ofNat C 5
    have e10 : (C 10 : ℂ[X]) = 10 := map_ofNat C 10
    rw [e4, e5, e10]
    ring
  have h1 := resultant_deriv hdeg
  rw [hnd, hlc] at h1
  norm_num at h1
  have hc0 : f.coeff 0 = -α := by rw [hf]; simp [coeff_X_pow, coeff_C, mul_assoc, coeff_C_mul]
  have hfle : f.natDegree ≤ 5 := hnd.le
  have h2 : resultant (X * g) f 4 5 = resultant X f 1 5 * resultant g f 3 5 := by
    have := resultant_mul_left X g f 5 hfle
    rw [natDegree_X, hg3] at this
    exact this
  have h3 : resultant X f 1 5 = -α := by
    have := resultant_X_pow_left f 1 5 hfle
    rw [pow_one, pow_one, hc0] at this
    exact this
  have hfe : f = r + g * p := by
    have h5 : (5 : ℂ[X]) * C (1 / 5) = 1 := by
      rw [← map_ofNat C 5, ← map_mul]; norm_num
    rw [hf, hr, hg, hp]
    simp only [map_mul, map_ofNat]
    linear_combination (-X ^ 5 - 2 * C α * X ^ 2) * h5
  have hpd : p.natDegree ≤ 2 := by rw [hp]; compute_degree
  have hrd : r.natDegree ≤ 2 := by rw [hr]; compute_degree
  have h4 : resultant f g 5 3 = resultant r g 5 3 := by
    rw [hfe]; exact resultant_add_mul_left r g p 5 3 (by omega) hg3.le
  have h6 : resultant r g 5 3 = (-1) ^ (3 * 3) * g.coeff 3 ^ 3 * resultant r g 2 3 :=
    resultant_add_left_deg r g 2 3 3 hrd
  have hgc : g.coeff 3 = 5 := by rw [hg]; simp [coeff_X_pow, coeff_C, coeff_C_mul]
  have h7 : resultant g f 3 5 = (-1) ^ (3 * 5) * resultant f g 5 3 := resultant_comm _ _ _ _
  have h8 : resultant f (derivative f) 5 4 = (-1) ^ (5 * 4) * resultant (derivative f) f 4 5 :=
    resultant_comm _ _ _ _
  rw [← h1, h8, hder, h2, h3, h7, h4, h6, hgc, hr, hg, OMA.P_mo_482888.small]
  ring
