import OMAStatements.S_mo_136995
import Mathlib

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_136995.main := by
  intro R _ I J E _ _
  refine ⟨{
    toFun := fun f => LinearMap.baseChange (R ⧸ I) f
    map_add' := fun f g => by
      apply LinearMap.ext
      intro z
      refine TensorProduct.induction_on z (by simp) (fun s x => ?_) (fun a b ha hb => ?_)
      · simp [LinearMap.baseChange_tmul, TensorProduct.tmul_add]
      · simp [map_add, ha, hb]
    map_smul' := fun r f => by
      apply LinearMap.ext
      intro z
      refine TensorProduct.induction_on z (by simp) (fun s x => ?_) (fun a b ha hb => ?_)
      · simp [LinearMap.baseChange_tmul, TensorProduct.tmul_smul]
      · simp [map_add, ha, hb]
  }, ?_⟩
  intro f s x
  exact LinearMap.baseChange_tmul f s x
