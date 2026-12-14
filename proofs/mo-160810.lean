import OMAStatements.S_mo_160810
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_160810

theorem OMA.solution : type_of% @OMA.S_mo_160810.main := by
  refine ⟨?_, ?_⟩
  · intro R A _ _ _ q T hT
    have hqq : (↑q⁻¹ : R) * (q : R) = 1 := Units.inv_mul q
    have hqq' : (q : R) * (↑q⁻¹ : R) = 1 := Units.mul_inv q
    have hcoeff1 : (↑q⁻¹ : R) * ((q : R) - 1) - (1 - (↑q⁻¹ : R)) = 0 := by
      calc (↑q⁻¹ : R) * ((q : R) - 1) - (1 - (↑q⁻¹ : R))
          = (↑q⁻¹ : R) * (q : R) - (↑q⁻¹ : R) - 1 + (↑q⁻¹ : R) := by ring
        _ = 1 - (↑q⁻¹ : R) - 1 + (↑q⁻¹ : R) := by rw [hqq]
        _ = 0 := by ring
    dsimp only
    constructor
    · calc T * ((↑q⁻¹ : R) • T - (1 - (↑q⁻¹ : R)) • (1 : A))
          = (↑q⁻¹ : R) • (T * T) - (1 - (↑q⁻¹ : R)) • T := by
            rw [mul_sub, mul_smul_comm, mul_smul_comm, mul_one]
        _ = (↑q⁻¹ : R) • (((q : R) - 1) • T + (q : R) • (1 : A)) - (1 - (↑q⁻¹ : R)) • T := by
            rw [hT]
        _ = ((↑q⁻¹ : R) * ((q : R) - 1) - (1 - (↑q⁻¹ : R))) • T +
              ((↑q⁻¹ : R) * (q : R)) • (1 : A) := by
            rw [smul_add, smul_smul, smul_smul, add_sub_right_comm, ← sub_smul]
        _ = (1 : A) := by rw [hcoeff1, hqq, zero_smul, one_smul, zero_add]
    · calc ((↑q⁻¹ : R) • T - (1 - (↑q⁻¹ : R)) • (1 : A)) * T
          = (↑q⁻¹ : R) • (T * T) - (1 - (↑q⁻¹ : R)) • T := by
            rw [sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
        _ = (↑q⁻¹ : R) • (((q : R) - 1) • T + (q : R) • (1 : A)) - (1 - (↑q⁻¹ : R)) • T := by
            rw [hT]
        _ = ((↑q⁻¹ : R) * ((q : R) - 1) - (1 - (↑q⁻¹ : R))) • T +
              ((↑q⁻¹ : R) * (q : R)) • (1 : A) := by
            rw [smul_add, smul_smul, smul_smul, add_sub_right_comm, ← sub_smul]
        _ = (1 : A) := by rw [hcoeff1, hqq, zero_smul, one_smul, zero_add]
  · intro R _ q a z hz
    have hqq : (↑q⁻¹ : R) * (q : R) = 1 := Units.inv_mul q
    have hqq' : (q : R) * (↑q⁻¹ : R) = 1 := Units.mul_inv q
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v w
      ext <;> simp [heckeMul] <;> ring
    · intro u v
      ext <;> simp [heckeMul] <;> ring
    · intro u
      constructor <;> (ext <;> simp [heckeMul])
    · ext <;> simp [heckeMul]
    · ext
      · simp only [heckeMul]
        calc (0 : R) * (-(↑q⁻¹ : R) * ((q : R) - 1)) + (q : R) * 1 * (↑q⁻¹ : R)
            = (q : R) * (↑q⁻¹ : R) := by ring
          _ = 1 := hqq'
      · simp only [heckeMul]
        ring
    · simp only [heckeMul, markov2]
      ring
    · simp only [markov2]
      calc z ^ 2 * (-(↑q⁻¹ : R) * ((q : R) - 1)) + z * (↑q⁻¹ : R)
          = (↑q⁻¹ : R) * z * (1 + (1 - (q : R)) * z) := by ring
        _ = (↑q⁻¹ : R) * z * (1 + (1 - a ^ 2)) := by rw [hz]
        _ = (↑q⁻¹ : R) * z * (2 - a ^ 2) := by ring
