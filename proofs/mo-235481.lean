import OMAStatements.S_mo_235481
import Mathlib

-- Problem: mo-235481
-- Upstream: https://mathoverflow.net/questions/235481
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_235481
open OMA.S_mo_235481

theorem hat00 (a b c : ℝ) : hat a b c 0 0 = 0 := rfl
theorem hat01 (a b c : ℝ) : hat a b c 0 1 = -c := rfl
theorem hat02 (a b c : ℝ) : hat a b c 0 2 = b := rfl
theorem hat10 (a b c : ℝ) : hat a b c 1 0 = c := rfl
theorem hat11 (a b c : ℝ) : hat a b c 1 1 = 0 := rfl
theorem hat12 (a b c : ℝ) : hat a b c 1 2 = -a := rfl
theorem hat20 (a b c : ℝ) : hat a b c 2 0 = -b := rfl
theorem hat21 (a b c : ℝ) : hat a b c 2 1 = a := rfl
theorem hat22 (a b c : ℝ) : hat a b c 2 2 = 0 := rfl
theorem rotX00 (t : ℝ) : rotX t 0 0 = 1 := rfl
theorem rotX01 (t : ℝ) : rotX t 0 1 = 0 := rfl
theorem rotX02 (t : ℝ) : rotX t 0 2 = 0 := rfl
theorem rotX10 (t : ℝ) : rotX t 1 0 = 0 := rfl
theorem rotX11 (t : ℝ) : rotX t 1 1 = Real.cos t := rfl
theorem rotX12 (t : ℝ) : rotX t 1 2 = -Real.sin t := rfl
theorem rotX20 (t : ℝ) : rotX t 2 0 = 0 := rfl
theorem rotX21 (t : ℝ) : rotX t 2 1 = Real.sin t := rfl
theorem rotX22 (t : ℝ) : rotX t 2 2 = Real.cos t := rfl
theorem rotY00 (t : ℝ) : rotY t 0 0 = Real.cos t := rfl
theorem rotY01 (t : ℝ) : rotY t 0 1 = 0 := rfl
theorem rotY02 (t : ℝ) : rotY t 0 2 = Real.sin t := rfl
theorem rotY10 (t : ℝ) : rotY t 1 0 = 0 := rfl
theorem rotY11 (t : ℝ) : rotY t 1 1 = 1 := rfl
theorem rotY12 (t : ℝ) : rotY t 1 2 = 0 := rfl
theorem rotY20 (t : ℝ) : rotY t 2 0 = -Real.sin t := rfl
theorem rotY21 (t : ℝ) : rotY t 2 1 = 0 := rfl
theorem rotY22 (t : ℝ) : rotY t 2 2 = Real.cos t := rfl

theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

theorem comm_eq : mat3Comm (hat 1 0 0) (hat 0 1 0) = hat 0 0 1 := by
  funext i j
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    norm_num [Fin.reduceFinMk, mat3Comm, mat3Mul, hat00, hat01, hat02, hat10, hat11, hat12, hat20, hat21, hat22, Fin.sum_univ_three]

theorem coeffs (v₁ v₂ v₃ : ℝ) (i j : Fin 3) :
    hat v₁ v₂ v₃ i j =
      v₁ * hat 1 0 0 i j + v₂ * hat 0 1 0 i j + v₃ * mat3Comm (hat 1 0 0) (hat 0 1 0) i j := by
  rw [comm_eq]
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;> norm_num [Fin.reduceFinMk, hat00, hat01, hat02, hat10, hat11, hat12, hat20, hat21, hat22]

theorem preserve (y y' : Fin 3 → ℝ → ℝ) (w : ℝ → ℝ)
    (hy : ∀ (i : Fin 3) (t : ℝ), HasDerivAt (y i) (y' i t) t)
    (he : ∀ (i : Fin 3) (t : ℝ),
      y' i t = mat3Vec (fun r c => hat 1 0 0 r c + w t * hat 0 1 0 r c) (fun j => y j t) i)
    (t : ℝ) : ∑ i : Fin 3, (y i t) ^ 2 = ∑ i : Fin 3, (y i 0) ^ 2 := by
  have h (s : ℝ) : HasDerivAt (fun u => ∑ i : Fin 3, (y i u) ^ 2) 0 s := by
    simp only [Fin.sum_univ_three]
    have hh := (((hy 0 s).pow 2).add ((hy 1 s).pow 2)).add ((hy 2 s).pow 2)
    have hd : (((2 : ℕ) : ℝ) * y 0 s ^ (2 - 1) * y' 0 s + ((2 : ℕ) : ℝ) * y 1 s ^ (2 - 1) * y' 1 s +
        ((2 : ℕ) : ℝ) * y 2 s ^ (2 - 1) * y' 2 s : ℝ) = 0 := by
      rw [he 0 s, he 1 s, he 2 s]
      norm_num [Fin.reduceFinMk, mat3Vec, hat00, hat01, hat02, hat10, hat11, hat12, hat20, hat21, hat22, Fin.sum_univ_three]
      ring
    rw [hd] at hh
    exact hh
  exact (is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0)

theorem rot_mem (t : ℝ) : isSO3 (rotX t) := by
  have n02 : (0 : Fin 3) ≠ 2 := by decide
  have n12 : (1 : Fin 3) ≠ 2 := by decide
  constructor
  · funext i j
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      norm_num [Fin.reduceFinMk, mat3Mul, mat3Transpose, mat3One, n02, n12, Ne.symm n02, Ne.symm n12, rotX00, rotX01, rotX02, rotX10, rotX11, rotX12, rotX20, rotX21, rotX22, Fin.sum_univ_three] <;>
      nlinarith [Real.sin_sq_add_cos_sq t]
  · norm_num [Fin.reduceFinMk, mat3Det, rotX00, rotX01, rotX02, rotX10, rotX11, rotX12, rotX20, rotX21, rotX22]
    nlinarith [Real.sin_sq_add_cos_sq t]

theorem rot_deriv (t : ℝ) (i j : Fin 3) :
    HasDerivAt (fun τ => rotX τ i j) (mat3Mul (hat 1 0 0) (rotX t) i j) t := by
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    norm_num [Fin.reduceFinMk, rotX00, rotX01, rotX02, rotX10, rotX11, rotX12, rotX20, rotX21, rotX22, mat3Mul, hat00, hat01, hat02, hat10, hat11, hat12, hat20, hat21, hat22, Fin.sum_univ_three] <;>
    first
    | exact hasDerivAt_const t _
    | exact Real.hasDerivAt_cos t
    | exact Real.hasDerivAt_sin t
    | exact (Real.hasDerivAt_sin t).neg

theorem conjugate (t : ℝ) :
    mat3Mul (mat3Mul (rotX t) (hat 0 1 0)) (mat3Transpose (rotX t)) =
      hat 0 (Real.cos t) (Real.sin t) := by
  funext i j
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    norm_num [Fin.reduceFinMk, mat3Mul, mat3Transpose, rotX00, rotX01, rotX02, rotX10, rotX11, rotX12, rotX20, rotX21, rotX22, hat00, hat01, hat02, hat10, hat11, hat12, hat20, hat21, hat22, Fin.sum_univ_three]

theorem minor_eq (a b c d e f g h i : ℝ)
    (hn : a^2 + d^2 + g^2 = 1)
    (hv : a*b + d*e + g*h = 0)
    (hw : a*c + d*f + g*i = 0)
    (hd : a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)=1) :
    e*i-f*h = a := by
  linear_combination a * hd - (e*i-f*h) * hn +
    (d*i-g*f) * hv - (d*h-g*e) * hw

theorem obj_bound (Y : Mat3) (hY : isSO3 Y) : 0 ≤ objJ Y ∧ objJ Y ≤ 1 := by
  rcases hY with ⟨ho, hd⟩
  have hc (i j : Fin 3) :
      Y 0 i * Y 0 j + Y 1 i * Y 1 j + Y 2 i * Y 2 j = if i = j then 1 else 0 := by
    have hh := congrFun (congrFun ho i) j
    simpa only [mat3Mul, mat3Transpose, mat3One, Fin.sum_univ_three] using hh
  have h00 := hc 0 0
  have h11 := hc 1 1
  have h22 := hc 2 2
  have h01 := hc 0 1
  have h02 := hc 0 2
  have h12 := hc 1 2
  have n02 : (0 : Fin 3) ≠ 2 := by decide
  have n12 : (1 : Fin 3) ≠ 2 := by decide
  norm_num [n02, n12] at h00 h11 h22 h01 h02 h12
  unfold mat3Det at hd
  have m0 : Y 1 1 * Y 2 2 - Y 1 2 * Y 2 1 = Y 0 0 := by
    apply minor_eq (Y 0 0) (Y 0 1) (Y 0 2) (Y 1 0) (Y 1 1) (Y 1 2) (Y 2 0) (Y 2 1) (Y 2 2)
    · simpa only [pow_two] using h00
    · exact h01
    · exact h02
    · exact hd
  have m1 : Y 2 2 * Y 0 0 - Y 2 0 * Y 0 2 = Y 1 1 := by
    apply minor_eq (Y 1 1) (Y 1 2) (Y 1 0) (Y 2 1) (Y 2 2) (Y 2 0) (Y 0 1) (Y 0 2) (Y 0 0)
    · linear_combination h11
    · linear_combination h12
    · linear_combination h01
    · linear_combination hd
  have m2 : Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0 = Y 2 2 := by
    apply minor_eq (Y 2 2) (Y 2 0) (Y 2 1) (Y 0 2) (Y 0 0) (Y 0 1) (Y 1 2) (Y 1 0) (Y 1 1)
    · linear_combination h22
    · linear_combination h02
    · linear_combination h12
    · linear_combination hd
  have htr : 4 * (1 + Y 0 0 + Y 1 1 + Y 2 2) =
      (1 + Y 0 0 + Y 1 1 + Y 2 2)^2 +
      (Y 2 1 - Y 1 2)^2 + (Y 0 2 - Y 2 0)^2 + (Y 1 0 - Y 0 1)^2 := by
    linear_combination -h00 - h11 - h22 - 2*m0 - 2*m1 - 2*m2
  have ht : 0 ≤ 1 + Y 0 0 + Y 1 1 + Y 2 2 := by
    nlinarith only [htr, sq_nonneg (1 + Y 0 0 + Y 1 1 + Y 2 2),
      sq_nonneg (Y 2 1 - Y 1 2), sq_nonneg (Y 0 2 - Y 2 0), sq_nonneg (Y 1 0 - Y 0 1)]
  have a : Y 0 0 ^ 2 ≤ 1 := by nlinarith only [h00, sq_nonneg (Y 1 0), sq_nonneg (Y 2 0)]
  have b : Y 1 1 ^ 2 ≤ 1 := by nlinarith only [h11, sq_nonneg (Y 0 1), sq_nonneg (Y 2 1)]
  have c : Y 2 2 ^ 2 ≤ 1 := by nlinarith only [h22, sq_nonneg (Y 0 2), sq_nonneg (Y 1 2)]
  have ab := abs_le_of_sq_le_sq' (by simpa using a) (by norm_num : (0 : ℝ) ≤ 1)
  have bb := abs_le_of_sq_le_sq' (by simpa using b) (by norm_num : (0 : ℝ) ≤ 1)
  have cb := abs_le_of_sq_le_sq' (by simpa using c) (by norm_num : (0 : ℝ) ≤ 1)
  unfold objJ
  constructor <;> linarith [ab.1, ab.2, bb.1, bb.2, cb.1, cb.2]

theorem hessian (c₂ c₃ : ℝ) :
    (3 * mat3Mul (mat3Mul (hat 0 c₂ c₃) (hat 0 c₂ c₃)) (rotX Real.pi) 0 0 +
      2 * mat3Mul (mat3Mul (hat 0 c₂ c₃) (hat 0 c₂ c₃)) (rotX Real.pi) 1 1 +
      mat3Mul (mat3Mul (hat 0 c₂ c₃) (hat 0 c₂ c₃)) (rotX Real.pi) 2 2) / 10 =
      -(2 * c₂ ^ 2 + c₃ ^ 2) / 10 := by
  norm_num [Fin.reduceFinMk, mat3Mul, hat00, hat01, hat02, hat10, hat11, hat12, hat20, hat21, hat22, rotX00, rotX01, rotX02, rotX10, rotX11, rotX12, rotX20, rotX21, rotX22, Fin.sum_univ_three, Real.cos_pi, Real.sin_pi]
  ring

end OMA.Aux_mo_235481

open OMA.S_mo_235481 OMA.Aux_mo_235481 in
theorem OMA.solution : type_of% @OMA.S_mo_235481.main := by
  refine ⟨⟨comm_eq, coeffs, preserve⟩, ⟨rot_mem, rot_deriv, conjugate, ?_⟩,
    ⟨obj_bound, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro T dw
    simp only [conjugate]
    norm_num [Fin.reduceFinMk, hat00, hat01, hat02, hat10, hat11, hat12, hat20, hat21, hat22, intervalIntegral.integral_zero]
  · norm_num [Fin.reduceFinMk, objJ, mat3One]
  · norm_num [Fin.reduceFinMk, objJ, mat3Mul, rotX00, rotX01, rotX02, rotX10, rotX11, rotX12, rotX20, rotX21, rotX22, rotY00, rotY01, rotY02, rotY10, rotY11, rotY12, rotY20, rotY21, rotY22, Fin.sum_univ_three, Real.cos_pi, Real.sin_pi]
  · norm_num [Fin.reduceFinMk, objJ, rotX00, rotX01, rotX02, rotX10, rotX11, rotX12, rotX20, rotX21, rotX22, Real.cos_pi]
  · intro θ hθ
    norm_num [Fin.reduceFinMk, objJ, rotX00, rotX01, rotX02, rotX10, rotX11, rotX12, rotX20, rotX21, rotX22, Real.cos_add, Real.cos_pi, Real.sin_pi]
    linarith
  · intro θ hθ
    norm_num [Fin.reduceFinMk, objJ, mat3Mul, rotY00, rotY01, rotY02, rotY10, rotY11, rotY12, rotY20, rotY21, rotY22, rotX00, rotX01, rotX02, rotX10, rotX11, rotX12, rotX20, rotX21, rotX22, Fin.sum_univ_three, Real.sin_pi, Real.cos_pi]
    linarith
  · intro c₂ c₃
    dsimp only
    have hfun :
        (fun ε : ℝ => objJ (fun i j => rotX Real.pi i j + ε * mat3Mul (hat 0 c₂ c₃) (rotX Real.pi) i j)) =
          fun _ : ℝ => 2 / 5 := by
      funext ε
      norm_num [Fin.reduceFinMk, objJ, rotX00, rotX01, rotX02, rotX10, rotX11, rotX12, rotX20, rotX21, rotX22, hat00, hat01, hat02, hat10, hat11, hat12, hat20, hat21, hat22, mat3Mul, Fin.sum_univ_three, Real.sin_pi, Real.cos_pi]
    refine ⟨?_, hessian c₂ c₃, ?_⟩
    · rw [hfun]
      exact hasDerivAt_const 0 _
    · rw [hessian c₂ c₃]
      intro hn
      rcases hn with h | h
      · nlinarith [sq_pos_of_ne_zero h, sq_nonneg c₃]
      · nlinarith [sq_pos_of_ne_zero h, sq_nonneg c₂]
