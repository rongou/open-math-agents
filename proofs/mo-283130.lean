import OMAStatements.S_mo_283130
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_283130.main := by
  refine ⟨?_, ?_⟩
  · intro K V W _ _ _ _ _ f n
    exact ⟨fun v v' => TensorProduct.map_tmul f f v v',
      fun vs => exteriorPower.map_apply_ιMulti f vs⟩
  · intro K V W _ _ _ _ _ m n b c
    refine ⟨fun A => ⟨(LinearMap.toMatrix b c).symm A, LinearEquiv.apply_symm_apply _ A, ?_⟩,
      fun f => LinearMap.toMatrix_transpose f⟩
    intro g hg
    rw [← hg, LinearEquiv.symm_apply_apply]
