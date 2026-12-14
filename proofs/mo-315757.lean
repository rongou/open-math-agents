import OMAStatements.S_mo_315757
import Mathlib

open Matrix

/-- For `n = 2`: in `SL_2(ℚ) × ℚˣ` the central involutions `(-1, 1)` and `(1, -1)` are
different, while every central involution `≠ 1` of `GL_2(ℚ)` is the scalar `-1`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315757.main) := by
  intro h
  obtain ⟨e⟩ := h 2 two_pos
  haveI : Fact (Even (Fintype.card (Fin 2))) := ⟨by decide⟩
  have key : ∀ z : SpecialLinearGroup (Fin 2) ℚ × ℚˣ, (∀ y, y * z = z * y) → z * z = 1 →
      z ≠ 1 → ((e.symm z : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = Matrix.scalar (Fin 2) (-1) := by
    intro z hz hz2 hz1
    have hcen : e.symm z ∈ Subgroup.center (GL (Fin 2) ℚ) := Subgroup.mem_center_iff.2 fun g => by
      apply e.injective
      rw [map_mul, map_mul, MulEquiv.apply_symm_apply, hz]
    obtain ⟨c, hc⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hcen
    have h2 : (e.symm z).val * (e.symm z).val = 1 := by
      rw [← Units.val_mul, ← map_mul, hz2, map_one, Units.val_one]
    rw [← hc] at h2
    have hcc : c * c = 1 := by
      have := congrFun (congrFun h2 0) 0
      simpa [Matrix.scalar_apply] using this
    rcases mul_self_eq_one_iff.1 hcc with rfl | rfl
    · exfalso
      apply hz1
      apply e.symm.injective
      rw [map_one]
      ext i j
      rw [← hc]
      simp [Matrix.scalar_apply, Matrix.one_apply]
    · exact hc.symm
  have ha := key (-1, 1) (fun y => by ext : 1 <;> simp) (by ext : 1 <;> simp)
    (fun h1 => by
      have := congrArg (fun z : SpecialLinearGroup (Fin 2) ℚ × ℚˣ =>
        ((z.1 : Matrix (Fin 2) (Fin 2) ℚ) 0 0)) h1
      norm_num at this)
  have hb := key (1, -1) (fun y => by ext : 1 <;> simp [mul_comm]) (by ext : 1 <;> simp)
    (fun h1 => by
      have := congrArg (fun z : SpecialLinearGroup (Fin 2) ℚ × ℚˣ => ((z.2 : ℚˣ) : ℚ)) h1
      norm_num at this)
  have hab : e.symm ((-1, 1) : SpecialLinearGroup (Fin 2) ℚ × ℚˣ) = e.symm (1, -1) :=
    Units.ext (ha.trans hb.symm)
  have := congrArg (fun z : SpecialLinearGroup (Fin 2) ℚ × ℚˣ =>
    ((z.1 : Matrix (Fin 2) (Fin 2) ℚ) 0 0)) (e.symm.injective hab)
  norm_num at this
