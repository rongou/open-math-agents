import OMAStatements.S_mo_280568
import Mathlib
-- Credit: @pankajarm

/-- The subgroup of `GL` whose image mod `I` has last row `e_last`. -/
def OMA.x202_H (R : Type) [CommRing R] (I : Ideal R) (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin (n + 1)) R) :=
  Subgroup.comap (Units.map (RingHom.mapMatrix (Ideal.Quotient.mk I)).toMonoidHom)
    { carrier := {B | ∀ j, B.val (Fin.last n) j = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (R ⧸ I)) (Fin.last n) j}
      one_mem' := fun j => rfl
      mul_mem' := by
        intro A B hA hB j
        simp only [Set.mem_ofPred_eq] at hA hB ⊢
        rw [Units.val_mul, Matrix.mul_apply]
        simp_rw [hA, Matrix.one_apply, ite_mul, one_mul, zero_mul]
        simp [Finset.sum_ite_eq, hB j, Matrix.one_apply]
      inv_mem' := by
        intro A hA j
        simp only [Set.mem_ofPred_eq] at hA ⊢
        have h1 : (A⁻¹ * A).val = 1 := by simp
        have key : ∀ j, (A.val * (A⁻¹).val) (Fin.last n) j = (A⁻¹).val (Fin.last n) j := by
          intro j
          rw [Matrix.mul_apply]
          simp_rw [hA, Matrix.one_apply, ite_mul, one_mul, zero_mul]
          simp
        rw [← key j]
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one] }

theorem OMA.solution : type_of% @OMA.S_mo_280568.main := by
  intro R _ I n
  refine ⟨OMA.x202_H R I n, fun A => ?_⟩
  show (∀ j, _ = _) ↔ _
  refine forall_congr' fun j => ?_
  rw [← Ideal.Quotient.eq]
  simp [Matrix.one_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
