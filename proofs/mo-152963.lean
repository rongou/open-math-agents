import OMAStatements.S_mo_152963
import Mathlib
open OMA.S_mo_152963
noncomputable section
private def D (c : Circle → Circle) (x : H) : H := ⟨fun i => (c i : ℂ) * x i, by
  change Memℓp (fun i => (c i : ℂ) * x i) 2
  simpa [Memℓp, norm_mul, Circle.norm_coe] using lp.memℓp x⟩
private theorem Dnorm (c : Circle → Circle) (x : H) : ‖D c x‖ = ‖x‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num) (D c x), lp.norm_eq_tsum_rpow (by norm_num) x]
  simp [D, Circle.norm_coe]
private def U : H ≃ₗᵢ[ℂ] H where
  toFun := D id
  invFun := D fun i => i⁻¹
  left_inv x := by ext i; change ((i⁻¹ : Circle) : ℂ) * ((i : ℂ) * x i) = _; simp
  right_inv x := by ext i; change (i : ℂ) * (((i⁻¹ : Circle) : ℂ) * x i) = _; simp
  map_add' x y := by ext i; change (i : ℂ) * (x i + y i) = _; exact mul_add ..
  map_smul' a x := by ext i; change (i : ℂ) * (a * x i) = a * ((i : ℂ) * x i); ring
  norm_map' := Dnorm id
theorem OMA.solution : type_of% @OMA.S_mo_152963.main := by
  classical
  refine ⟨U, ?_⟩
  have h (z : ℂ) : (∃ v : H, v ≠ 0 ∧ U v = z • v) ↔ ‖z‖ = 1 := by
    constructor
    · rintro ⟨v,hv,e⟩
      have h' := U.norm_map v
      rw [e, norm_smul] at h'
      nlinarith [norm_pos_iff.mpr hv]
    · intro hz
      let i : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
      let v : H := lp.single 2 i 1
      refine ⟨v, ?_, ?_⟩
      · intro he
        have this := congrArg (fun x : H => x i) he
        simp [v, lp.single_apply] at this
      · ext j
        change (j : ℂ) * v j = z * v j
        by_cases e : i = j
        · subst j; rfl
        · simp [v, lp.single_apply, Pi.single_eq_of_ne (Ne.symm e)]
  exact ⟨h, fun m α => by simp only [h]⟩

