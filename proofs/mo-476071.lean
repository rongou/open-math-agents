import OMAStatements.S_mo_476071

-- Problem: Unitary representation of the rotation algebra A_θ on ℓ²(ℤ, ℂ) (MathOverflow 476071)
-- Upstream: statements/mo-476071.lean (declaration OMA.S_mo_476071.main)
-- Credit: @yhay81

namespace OMA.P_mo_476071

private noncomputable abbrev H := lp (fun _ : ℤ => ℂ) 2

private lemma two_pos_real : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num

private lemma mem_shift (k : ℤ) (x : H) : Memℓp (fun n : ℤ => x (n + k)) 2 := by
  rw [memℓp_gen_iff two_pos_real]
  have hx : Summable (fun n : ℤ => ‖x n‖ ^ (2 : ENNReal).toReal) :=
    (memℓp_gen_iff two_pos_real).1 x.2
  exact (Equiv.addRight k).summable_iff.2 hx

private noncomputable def shiftOp (k : ℤ) (x : H) : H :=
  ⟨fun n => x (n + k), mem_shift k x⟩

private lemma norm_shiftOp (k : ℤ) (x : H) : ‖shiftOp k x‖ = ‖x‖ := by
  rw [lp.norm_eq_tsum_rpow two_pos_real, lp.norm_eq_tsum_rpow two_pos_real]
  congr 1
  exact (Equiv.addRight k).tsum_eq (fun n : ℤ => ‖x n‖ ^ (2 : ENNReal).toReal)

private noncomputable def shiftEquiv : H ≃ₗᵢ[ℂ] H :=
  { toFun := shiftOp 1
    invFun := shiftOp (-1)
    map_add' := fun _ _ => by ext n; rfl
    map_smul' := fun _ _ => by ext n; rfl
    left_inv := fun x => by ext n; simp [shiftOp]
    right_inv := fun x => by ext n; simp [shiftOp]
    norm_map' := norm_shiftOp 1 }

private lemma norm_phase_coeff (θ : ℝ) (n : ℤ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * n * θ)‖ = 1 := by
  have h : (2 : ℂ) * Real.pi * Complex.I * n * θ = ((2 * Real.pi * (n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma mem_phase (θ : ℝ) (x : H) :
    Memℓp (fun n : ℤ => Complex.exp (2 * Real.pi * Complex.I * n * θ) * x n) 2 := by
  rw [memℓp_gen_iff two_pos_real]
  have hx : Summable (fun n : ℤ => ‖x n‖ ^ (2 : ENNReal).toReal) :=
    (memℓp_gen_iff two_pos_real).1 x.2
  convert hx using 1
  ext n
  rw [norm_mul, norm_phase_coeff, one_mul]

private noncomputable def phaseOp (θ : ℝ) (x : H) : H :=
  ⟨fun n => Complex.exp (2 * Real.pi * Complex.I * n * θ) * x n, mem_phase θ x⟩

private lemma norm_phaseOp (θ : ℝ) (x : H) : ‖phaseOp θ x‖ = ‖x‖ := by
  rw [lp.norm_eq_tsum_rpow two_pos_real, lp.norm_eq_tsum_rpow two_pos_real]
  congr 1
  refine tsum_congr fun n => ?_
  change ‖Complex.exp (2 * Real.pi * Complex.I * n * θ) * x n‖ ^ (2 : ENNReal).toReal = _
  rw [norm_mul, norm_phase_coeff, one_mul]

private noncomputable def phaseEquiv (θ : ℝ) : H ≃ₗᵢ[ℂ] H :=
  { toFun := phaseOp θ
    invFun := phaseOp (-θ)
    map_add' := fun x y => by
      ext n
      change Complex.exp _ * (x n + y n) = Complex.exp _ * x n + Complex.exp _ * y n
      ring
    map_smul' := fun c x => by
      ext n
      change Complex.exp _ * (c * x n) = c * (Complex.exp _ * x n)
      ring
    left_inv := fun x => by
      ext n
      change Complex.exp (2 * Real.pi * Complex.I * n * (-θ : ℝ)) *
          (Complex.exp (2 * Real.pi * Complex.I * n * θ) * x n) = x n
      rw [← mul_assoc, ← Complex.exp_add]
      have h0 : (2 : ℂ) * Real.pi * Complex.I * n * (-θ : ℝ) +
          2 * Real.pi * Complex.I * n * θ = 0 := by
        push_cast; ring
      rw [h0, Complex.exp_zero, one_mul]
    right_inv := fun x => by
      ext n
      change Complex.exp (2 * Real.pi * Complex.I * n * θ) *
          (Complex.exp (2 * Real.pi * Complex.I * n * (-θ : ℝ)) * x n) = x n
      rw [← mul_assoc, ← Complex.exp_add]
      have h0 : (2 : ℂ) * Real.pi * Complex.I * n * θ +
          2 * Real.pi * Complex.I * n * (-θ : ℝ) = 0 := by
        push_cast; ring
      rw [h0, Complex.exp_zero, one_mul]
    norm_map' := norm_phaseOp θ }

end OMA.P_mo_476071

open OMA.S_mo_476071 OMA.P_mo_476071 in
theorem OMA.solution : type_of% @OMA.S_mo_476071.main := by
  intro θ
  refine ⟨shiftEquiv, phaseEquiv θ, fun x => ?_⟩
  ext n
  change Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℤ) : ℂ) * θ) * x (n + 1) =
    Complex.exp (2 * Real.pi * Complex.I * θ) *
      (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * θ) * x (n + 1))
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring
