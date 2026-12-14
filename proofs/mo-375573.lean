import OMAStatements.S_mo_375573
import Mathlib.Data.ZMod.Basic

private def blockSubgroup (N : ℕ) : Subgroup (Matrix.SpecialLinearGroup (Fin 3) (ZMod N)) where
  carrier := {A | A.1 2 0 = 0 ∧ A.1 2 1 = 0}
  one_mem' := by simp
  mul_mem' := by
    rintro A B ⟨hA0, hA1⟩ ⟨hB0, hB1⟩
    rw [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_mul]
    simp [Matrix.mul_apply, Fin.sum_univ_three, hA0, hA1, hB0, hB1]
  inv_mem' := by
    rintro A ⟨hA0, hA1⟩
    have hmul : (A * A⁻¹).1 = (1 : Matrix (Fin 3) (Fin 3) (ZMod N)) := by
      rw [mul_inv_cancel]; rfl
    have h22 : A.1 2 2 * (A⁻¹).1 2 2 = 1 := by
      have h := congrFun (congrFun hmul 2) 2
      rw [Matrix.SpecialLinearGroup.coe_mul] at h
      simpa [Matrix.mul_apply, Fin.sum_univ_three, hA0, hA1] using h
    have h20 : A.1 2 2 * (A⁻¹).1 2 0 = 0 := by
      have h := congrFun (congrFun hmul 2) 0
      rw [Matrix.SpecialLinearGroup.coe_mul] at h
      simpa [Matrix.mul_apply, Fin.sum_univ_three, hA0, hA1] using h
    have h21 : A.1 2 2 * (A⁻¹).1 2 1 = 0 := by
      have h := congrFun (congrFun hmul 2) 1
      rw [Matrix.SpecialLinearGroup.coe_mul] at h
      simpa [Matrix.mul_apply, Fin.sum_univ_three, hA0, hA1] using h
    constructor
    · calc (A⁻¹).1 2 0 = ((A⁻¹).1 2 2 * A.1 2 2) * (A⁻¹).1 2 0 := by
              rw [mul_comm ((A⁻¹).1 2 2), h22, one_mul]
        _ = (A⁻¹).1 2 2 * (A.1 2 2 * (A⁻¹).1 2 0) := mul_assoc _ _ _
        _ = 0 := by rw [h20, mul_zero]
    · calc (A⁻¹).1 2 1 = ((A⁻¹).1 2 2 * A.1 2 2) * (A⁻¹).1 2 1 := by
              rw [mul_comm ((A⁻¹).1 2 2), h22, one_mul]
        _ = (A⁻¹).1 2 2 * (A.1 2 2 * (A⁻¹).1 2 1) := mul_assoc _ _ _
        _ = 0 := by rw [h21, mul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_375573.main := by
  intro N hN
  have : NeZero N := ⟨by omega⟩
  let π : Matrix.SpecialLinearGroup (Fin 3) ℤ →* Matrix.SpecialLinearGroup (Fin 3) (ZMod N) :=
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))
  let Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ) := (blockSubgroup N).comap π
  refine ⟨Γ, fun M => ?_, ?_⟩
  · change ((M.1 2 0 : ℤ) : ZMod N) = 0 ∧ ((M.1 2 1 : ℤ) : ZMod N) = 0 ↔
      (N : ℤ) ∣ M.1 2 0 ∧ (N : ℤ) ∣ M.1 2 1
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  · have hker : π.ker ≤ Γ := fun M hM => by
      change π M ∈ blockSubgroup N
      rw [MonoidHom.mem_ker.mp hM]
      exact (blockSubgroup N).one_mem
    have : Finite (Matrix.SpecialLinearGroup (Fin 3) (ZMod N)) :=
      Finite.of_injective (Subtype.val : Matrix.SpecialLinearGroup (Fin 3) (ZMod N) → _)
        Subtype.val_injective
    have : π.ker.FiniteIndex := Subgroup.finiteIndex_ker π
    exact Subgroup.finiteIndex_of_le hker
