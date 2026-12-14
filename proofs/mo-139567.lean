import OMAStatements.S_mo_139567
import Mathlib

open Matrix

private def L : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 2]
private def M : Matrix (Fin 2) (Fin 2) ℂ := !![2, 1; 1, -1]

private theorem gcomm (P Q : Matrix (Fin 2) (Fin 2) ℂ) (hp : P.det ≠ 0) (hq : Q.det ≠ 0)
    (h : ∀ i j, P i j = 0 ∨ Q i j = 0) :
    P * P.conjTranspose * (Q * Q.conjTranspose) = Q * Q.conjTranspose * (P * P.conjTranspose) := by
  simp only [det_fin_two] at hp hq
  rcases h 0 0 with _ | _ <;> rcases h 0 1 with _ | _ <;>
    rcases h 1 0 with _ | _ <;> rcases h 1 1 with _ | _ <;> simp_all
  all_goals ext i j; fin_cases i <;> fin_cases j <;>
    simp_all [mul_apply, Fin.sum_univ_two] <;> ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_139567.main) := by
  intro H
  have horth : (L.conjTranspose * M).trace = 0 := by
    norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, L, M, map_ofNat]
  obtain ⟨U, V, hUV⟩ := H 2 2 L M horth
  have hd (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : X.det ≠ 0) : (U.1 * X * V.1).det ≠ 0 := by
    rw [det_mul, det_mul]
    exact mul_ne_zero (mul_ne_zero (UnitaryGroup.det_isUnit U).ne_zero hX)
      (UnitaryGroup.det_isUnit V).ne_zero
  have hc := gcomm _ _ (hd L (by norm_num [L, det_fin_two]))
    (hd M (by norm_num [M, det_fin_two])) hUV
  have hU : U.1.conjTranspose * U.1 = 1 := UnitaryGroup.star_mul_self U
  have hV : V.1 * V.1.conjTranspose = 1 := mem_unitaryGroup_iff.mp V.2
  have hU' (Y : Matrix (Fin 2) (Fin 2) ℂ) : U.1.conjTranspose * (U.1 * Y) = Y := by
    rw [← mul_assoc, hU, one_mul]
  have hV' (Y : Matrix (Fin 2) (Fin 2) ℂ) : V.1 * (V.1.conjTranspose * Y) = Y := by
    rw [← mul_assoc, hV, one_mul]
  have hLM := congrArg (fun A => U.1.conjTranspose * A * U.1) hc
  simp only [conjTranspose_mul, mul_assoc, hV', hU', hU, mul_one] at hLM
  have h01 := congrArg (fun A => A 0 1) hLM
  norm_num [mul_apply, vecMul, dotProduct, Fin.sum_univ_two, L, M, map_ofNat] at h01

