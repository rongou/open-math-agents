import OMAStatements.S_mo_182256

open OMA.S_mo_182256

namespace OMA.P_mo_182256

theorem part1 {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ) :
    rowSimplex (M * N) = N.vecMulLinear '' rowSimplex M := by
  unfold rowSimplex
  rw [LinearMap.image_convexHull, Set.image_insert_eq, map_zero, ← Set.range_comp]
  congr 2

end OMA.P_mo_182256

theorem OMA.solution : type_of% @OMA.S_mo_182256.main := by
  intro d M N
  refine ⟨OMA.P_mo_182256.part1 M N, ?_, ?_⟩
  · intro u v
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul_transpose]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
  · intro hM
    have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
    refine ⟨?_, ?_⟩
    · rw [← OMA.P_mo_182256.part1, Matrix.mul_nonsing_inv M hu]
    · intro i
      rw [Matrix.vecMulLinear_apply]
      have h := Matrix.nonsing_inv_mul M hu
      rw [← h]
      rfl
